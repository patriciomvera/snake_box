import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c69857)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1288a0)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a85d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239452865)) (.fork (leaf 0xe618c29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xd618c2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b124a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d88a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x111197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc838e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcdd94242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff260)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43b869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc658523e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1141fb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12589a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c63867)) (.fork (leaf 0x102175) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcbd9031e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10c145) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x10f19b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeddd4254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x131832)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101df)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19a2b44680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1308b0)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17626c4581b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbfd782ee)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1298a2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1ed)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc758723e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf63ea)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63d479873)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c416)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdbdb024a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394668c5)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d197) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe75c738c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x121892)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x106a0b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x110a1f)) (.fork (leaf 0x11419b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee5d53a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdedb624c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1181df)) (.fork (leaf 0xfe1bc35867) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf83ee)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2444680d) (leaf 0x142854))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x130830)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x108159) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc357f23c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb255d2b8)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822c4578ad) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdc5b1360)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x1378be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x117197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x129822)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x20220438841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff3fc)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b448831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b859) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc6d8623e)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12b8a6)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x11318d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdb5af24a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf5de4258)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121812)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45588d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd3f8)) (leaf 0x1181d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12781e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4561234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x10f1fb)) (.fork (leaf 0x11219b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12689c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc53827) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12e82c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1318b2)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1121df)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xffdf825e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b452825) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x101dfc260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x107145) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1111e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe95cb252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1ed)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f725e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0x11b806)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf0dda256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5388f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdbdb035e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc8250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcd593242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x102dfe3fa)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb5563234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1121fb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11e88c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeb5cf252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1005f925e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x133836)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12be31f8570895b184c30b89b0891b090c24644979b7e0fac6e0448d88420f8c21a8456890338242418e0a88f7239c20944778f2e28a43ca446f8ef629543bc44619c32091470d445f8dae292436e4455941e0cba229c79b0f3a26c2225c73f134510c64cb85e3147617820f5cc1503d6305a204c78f14aa1e321e1c8c911a20f0c4d043cd8e5224ac4334207840e26721c2c385133d080e101899c878b0f6c4ff83dc87870da420c43c1842e0e84398879480bf017c2a0899e877f265c28086150bd50ef611986470af215c21ddc12b07a90ee6315862f05a10eae2ca860287531a7c1d043a78f22294c3ca43a590a2214c10043a18f3e1e6410b439d933a07340b08202873725444d243958a021e7c3bf438f86d611ca1c5c37b0707127423442d1902a0e0a167c2cf05a207f21c2c2bb0fd20e0e40c821680b7016c331437780de07721b3c59510a615c21a4c60d146e181a19fc0df01c2083a19dc99b093e01cc0ee4329893e11a20f3c99b03ce278c0f142c186ea213c4d042bb933e1f940ea87e8856f0aec15b81fc857f0b0415f81fc864738ec725427984f231e2190c27918ed0c7e13c8c74861709e4639430984f231c2066c0cd17150c160668b8885ff03345c342f9819a2e1217bc0cd170509361268b7c85eb09345bd42ef849a2de2174c24d16ed0b8e1268b74849f093c5af42df849e2d7216dc24f16b50b5e1278b5885ab093c5ab42cd84f62c0a165c27b16010af613d8afe855f09ec57e42ad82662b82134c26915a10aa61348ace84d709ac561427d84d62b02128cab304fa094455242a384fa2a82150c98d0a0d09d64c7827484c3262c13041159316045214fc9a312a21cf444a42978f860a461ac832c851f1834514860a851b0b1c0fe42898b1e182a143c6110afe17a2142c725114a1d62140c0d5132909fe645873f191909e6636800118dd09965b0858716c5096e1a38332804f2654068802701ad094e02c8054849f2d4c1198b54849b2dc45b9812d8b3a266c09689a284972d844ef8b6284932e345c7815382a616ec4cb40cd96fe08fc5c0400b80162cb459e400b84fe033413d8b0504ae2bdc13c8ae704d22b5c126824b049e094c12d8249001639247238a668017002c53a424984922a0a12dc25b1519094e1298a9a849f093c555424b84962aea126c2651591033613d8257026609a41358b1716322c1c5848b0315e62bd45748ae315a22b0c0668251049a2a8c5528a9f152604d454840cd95662ab4066899484ff2c6c594427d84fa2a3c1118a9084fb0934549427b95f208f457d4257826609e4572413384f609f412b8251049a2ad455b8aaf15462a9454f8a9302662a4213ec26b158909ee1348ad284f309e41358265158d09e61348ad484d72af40018abe84d32b2c1188acc84cb092c12b8ab88497093c1258aa8849f094c1278a9884a7096c1298a8a84b7096c1328e471c8a2992132c00b14e5096e1248a8084af092c1288aa68497093c1258a96849f094c1278a8884a7094c12b8e451c86298a12bc00b14e1094e1248a7e84a3092c1268a948497093c1258a86849f093c1288e431c822982128c00b14dd093e1248a7c849b092c542824d049e38fc71e8a5c849f002c535424d849229e2125c24b049a390471f8a5e849b002c536424b94f609264c78a768017262c53440098012289400542478012288c00542458012288400542438012287c0054241801228540054007801227ec0054005800a2704003423f800a26fc003423d800a26f40034003800a26ec0034001800226e40014233800226dc0014231800226d40014223800226cc0014217932226344d6420f931e262c4d54201931a26444d441fd9316263c4d341fb8016261c00441f98016261400441f78016260c00441f58016260400441e9907e002a0edc757000d07663a9800683af1d4400341d58e9e001a0e9c74d000d07463a48006837f1d1c00341bd8e22000a0d5c5b1000d06662d78006832f16b400341958b56001a0c8c5a9000d063e2d18006831b168400341898b3e001a0c3c56f000506162b0800682e7157c00341698aba001a0b3c55b000d057e2aa8006828b14ac00141438a4a001a0a0c521000d04fe28f8006827b146c003413b8a2e001a09cc4f5000504de2798002826b13bc001413389da000a098c00709d60012097c00709d20012093c00709ce001208cc00709ca0012087c00709c60012084c00709c20012081c00309ba0002080c00309b2000207fc00309aa000207ec00909a6002a07dc00909a2002a07cc009099e002a07bc009099a002a07ac4c9001103ce261800881e3130400440cf89760022064c4b9001102b625b8008814712d4004409789660022043c4af00110216229800881070d9c004408184fa001203fc27b000901f6129800080f709440004079848a0022031c13b0009018609b800480bb040c000405381fe0002028c0fb0001013e07b8000809b03d4000404b810e0012024c07d0009011e0298000808b0134000404380960002020c047000900fe0228004807b00fc002403b807a0012013c03b000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x26921eac3d51345193633389988c9719944cc463d800e1c1a2f5c5eb132d18ee00087148c73090c477463790d2268231ac897134518c644f89a28c5f22644d14245848a2582315c0050eb1131644a89a2848f091c26240c18182264a307c6d5133918363f5899e8a931f9c4cf42558002095203bc077132215222fec7e9133d149e0018526875f0ebc4d045f984660412170c2e1133d0b9e173899e85cb0b944cf45f784620152062c0c5132502f605e8992817f02fc4c940c38186264a011c22300450ede1db89a0875b0eb44d043b3876626821d8c3b113410f5e1eb89a287bf0f7c4d143dd87ba268a1edc3db1345115e1218456830306044cb417b82f6265a0bbc177132d05f60be899682ff05fc4cb4571846615c20f0c1e11335078e0f1899a83bf077c4cd41e583ca266a2f9c86d1341179e2f389968bd317a44cb45e38bc6265a2f8c86f134117be12389768bcb246c4d245e1923e26922efc6db1339177633189988b7721944d04505923a2692265c9191349034e069899481a303444ca446b88d62692104c2091339082e105899c87e708c429b43ed8dae267216dc6d31339002600484ca857b0fb41f989ae84d72684464852f0a3100b60168505132d024616d809116922d2c5a08b3f1636264c0738b2b16622c7c1358b07013a2c22048c2bd165616ec4c98b1b163e09ac583809116111766115820c82f305e44cb429385260a640fe40db9346129c4d1812b01b5028605380a103f9174e1a383308ba3265411b803301a1173e5e1861917890f361e689a08b9b0dcc0fe45cb8012132a06bc0d7132913de111875d0a2613da144c6110511172640f88271361164e2c98ab0857b0af459a447f88fe383a2e0c47f1c1916ee15e8b368493092456e45678ace2bb22d9c14f02aa0a322d8c99b00ea08dc0ee45af933e1ca441887e48b5b267c1a385ab8e521fb22d4c42908860da420d45a79a5a206c69745a5804e083a2d1c6270372085c2d0c005041d167e629823518a116766128c091801166e66e87a119bd166641089b08b2f0cb44eb83368887238422189a28abf04ac1ee45338742157c10b444d815208321ecc12913350e0e494892513610b2e1588332855b0ccc500832c84f7205c40989b084af1ee43de824f8706269211ac6fd133a08d44ca424d933a084c102424b839e07340fe413387b2268a06dc44d0a65033611184f6818f26643358a330ccd01ee02e807b03f902c64ca8281139e036a005c24b0b2e0334126826916de093c16582ad001604cc12b827b169e2d4458d80c7160e2cfc56c80b11325031e5708af50b322c1c59f8ae9018e26522cccb0315e22c0458a8b25165a2ce2156c2ad16222c6c59142cb96360b2c5928b3b00162d422cbc1571731092e5d68bab0b2e2e6c1258b9c8b2f09a45b582f5060a0b7e0ab8b9684d30b7c2cb82bd167609a41658b268b2f2d3415e8b2d16690af61348b1b164509ae1288b0c84d309441568b1284a30af42cb859904d209ac2c982508b33092456f45978ace2bba2c9caad0a2a2aba2c8cc5f000e31822c6cc99000a326a2bbcca70ebe32a22b7c9951ad20d946b34481890226846f088cb1bbd12066ef842b1bc111fe23f8e0b0a5e382223fc9a10902382c23f8e08890312044d2456d9c56091c71642cd9c66002471a42cb855a2c54166856704ae2bca156c2cb0ada0924156456d8ace2bc2124cad913322b6c02f899282af2e340ab8b8d049226742e08b8e82af265c0ab8b8e84ff323413f89a304e6322a0eec1dd133515ae4cc892d0ad31614331456795d201dc5754563847a083a2b0c58f0c11157e39187828abb20bc41689b08ab719a44cc43fd9b7e0ff46e045598f4a085a2a7c99f0a7e20ac2a74557933224bc33245559b7e0fc46e041438c0e15140a182168a9f267c2a58a570fd515362a186a108a5152e3f1899e8a8f06ec4d745458c06063430345438d4a1aa41d045419a5a34bc26c8829133d14f64d2891714ae247a146c2c3051911fe23f852f134111b623689a48a6b0bec03f83008a6709c41ea45318bca265a0a9c1530b822672297c93f133114b609481dc8a57023c4ca45298f1a223c302452587ce0fa4107452387120e1c0fe4521884610b44d7451f8f5e1ed410b451d8fca267a28dc47d06de11ca28cc8671341145e6df88a91b811436412882b042d142e4d083e902220eca283c41b140e10521dac9a107d204441da4503934609b41f383df13c20f62160c2c1082907ce60a81f3182d13fe318862f136113d61d2889489e738442558e128903382470584811262267a278c8ab116226c2277cbc917bd036606c899489db26742db86dc89d71fb44cf44b78e7a237c204436b86d612da274c37b09cf11042094205840a2672272c403135d138e2de857b0ae113862098a17082d137e6f982431be913764f9820489b70dbc23844d99a5a0c3469744d79b7e370445988b5042d13564ca823701b5134e06d899489a3085c267c7230fd903564ca89cd01a9133648d8a49124113261988a0d065901de03b8994898f340468a42419aea09046bb44bf9c2a12fa261c72913411306162832c88c3118470f44bf88c2387225dc5b50b2a0ef225cc94b128626c225bc47d08e112d644d89a289671ca44cf425d84ba1cb44d044b19346225c52d889a84c327f44d0872d04c1)) (q (ReplayFast.packedGroup 6 0x5043c14385933e0e14168853f09a1183616882170e461832283c4290a0d1d264cf8729127a14723a3c15b08251d1629d864a8e87056c22484128e8310dc210841c84d72684394858504d5087e4ce8211043e082239fc995015208ac06844839282120c4cf473b8bba05a42ad470593421bdc38240db874e036a39ac99f127a16ba276c6e509d91cb6234849f13351ab604a809903f915662ac86a70d561c6a2acc6a30d561ab4353855913611c6e3d382168e33072c0e486d68e2f09cc40782fa8e2b265c0bd89dd03011c4e0a684e68e2305840b1828c8e1f24f44cc470d8b8a170c100470b8b8e10522dec14f03f90ce61ac808f067106fe3c68791037e050a227c5bf0b7a0802066c4fd0199036e4d1812b094e036c3ca879104e6113c1ea4709934224f439486368e0f085c1d087330f2d1c164d085f10be61c942c1821683af17cc0eb85188e07211442382008e031c7c31d46ff933e14fc32681850bf91bf621386ee8df3026c29746f7914a229c10b46f386ea0da41bd89a1125a132a377c41513da10722e6c3710b991bb6137825486d70dac4d246e3934a127c23486df839607240fe46dd84b2095236dc1250bf11b660bb89e502f106960d081a5041d14be114821302920832241c52f090626821a5c34b1062267a36bc29b053a07f236ac84b109a0802369c84b0d9b1cdc31d46c59a7634f426c8d211a063432360c99d0b6e1b942ef449393460f9424983de8d73264c06289cb017d1ad64d184a702520f52338cd991b5d0c2e6c48d5d061519be6998d468cd7342469146699a123472333cce319f1199665c8ccc8b2332e466945778b2215da2d1cc1b1861167e60d8c3685ef0bdc602458d97de30122b6cbef18150b8e1718bde82af055c5dc455397422ee2184c15717650ba65d08bb2855309fc2cf8ce484ff09fc2c68cce84ff09fc15482e90612320a13fc27f19750aa62a982a90ce231222a9c5510cde30ca2a8c4e30cd63072271c2f70cd2301a17bc2f70cce2fc217bc2e30cca2f82171c2bf05ee2f2a15fc15705c62ed2129c23100260afc129415785aa055c5d1409386ca20da02ac231012601640e1805489bf187c0d885a2895f170c42382330b2a15f425744bd8466213432a84e289131c042a9448192be1542228c96d1071099e228826684fb12f42444117897a045a128c251166209f42b68b4685ab094416a84df166511fe240847e8b27164c23f4675890219d2354c5930ce91a966de8dce8d4336ec6e7469d9b7a373234dcdbb1b991a666c88da68d2f36446d246959aa60c82349cd2b1a811a466948d408d1f34ac69f468d9a5234fa345cd011a2d1a2666c8cee8d0f336c677468599b633c2341c2ff198909e661e82788d0330fc13c467f9822309a33ecc13185119ee5f38bfa8017002c5eb467980162f52128c67904a22c3a33ccb0b16410b3671182cc860b388416642f59c46389a16fce211c4d02460488bbc854702445dd400b8122002c5e0426985462e92048c67905be0c1417a809104d22db233cc2a3175119de1518ba6859b389416644619c2e118223fce0708fd19d6702847e8b83380c2e046739c021702240cddd0901164e6ed84808adf375c2c945679ba6159a190cd6506410c7e6b1831e84833584120856f1add09061208d7c8b3f332c2c6c27f196d0bfe64482fe85f3321c17c42ef990a0bba2bbcc8105d109fe18485770b1a31fc13f8c8e8b1b163464e45778aee32aa13ccc4f04f10b5e62682d6855f312c1574591988e0aa2184c67106121644622859f18a916462c88c628ce330bc337cc190cd7300c334cbed0ccf2f74332cbc705ef2ec4171c157173d0b565a2827c82af15b40ab82f705c62d945a182d482af055c5c8456d965e137e5858b1c84932a7c1244323953a0922166c323059a15b471842cd859a38e2191c32309be15b471744df859a38da240c4df1be212046f344df89be37ea2c9c5931bde12046f2459389be37e22b3c5671bda12046f1456789be37da190c3210ade35ca190c2411b010c7e18f856f1ae10c7e1208d7e86170c2c2b78d6c861709046bd42ff85fe0c2c13f8c968617163465242ff8aee32ca17cc2f905fe09fc64a42ff8b1a328a17cc57719610bbe17782f904fe324a17cc58d19410bbe2bb8cae85d30ba4177827f19210bbe2c68c9e85d315dc656427984f20ba42cf8c5c85d3164463542d786420b5c2cf8c5a85af164463442af863e0abc2cf8c58855f164463342a986160aa42cf8c568553164463242a385460bfc0488b6905dd0a8e0ab8b9484fb09f417c82e905ae2d9a13ec15717250926157856704920aa413e82a30b2516262c48998870300b44c943758702268c1ba88491341198e6f484431bd51596426857d0c8e15c21b2c36513290a46111856503fa265414d8290820b08cc0ac8125020916666968d2f0a821662330c99d02a209322d6c3410b5914e61a0899f125616b229bc2310a7214da2b0c6110ac1197e164835905590d7e199835f13290db6119836d0216041232ec231011201bc02a44db934a11f426d465b8152070411581610419195e118807300a9194e1188059056a0152143c287132d0a16002828486cf08cc1b3438b87162692328c30113fe0c0a327c9990cd628ac33440d581aa036225dc8530975117e22f899c88d311a44d2447188e2) (q (ReplayFast.packedGroup 6 0x30541398c1682f7265c109817a836f0e9447041b3836606dc4d741138226161c4cb491d80e217da48dc089011607f248ccd3b1b92245e6a78db7063e24262518da0918f1b9c46385ee920b268c22083d49207268c22083dc87f30fe445489a2920303444e980d28b1326842c485ba85cf04b42fc410d8216043431b42e1933e0b9c4e582e091f723ec4d0462f934618c451b862e91ff01d418048ad915a264a47ec6e5089e183a47dc637146217c247cc82b0dee23de0018317041d23d649785dc91e300bc10748ef80ea266a476c18f0c1123ae496892291d3266c0f289cd03c110660a9841891c708d4471899a853f237c14f48e380ea077246cc8d9133123864a8892291b7265c089817c8dd31b94374817a91b3190c2b548d7823a053c2fc4113822616244d048d591a6009c29a820e83b3166c67341418f0605040ec8216838f071c4cd48d3932a037c03580d691a326940e2832883732f0c5e281b10372083a44fc361101301d417d406382f2018c0bd47b581c603944d742d584a20b544328b2a856f0adc3b847b3847e085a3b5c6d50e011d5646e879d0f95198e3aa866310111d564d086631b721a9444f87548d2b198c3d987b519da33fc673876a8cef198c3aa45938cc6164a2bbc7b30d290c2e3da87b30615159e331856684831ecc120426584ca19da2a8c7b10aed0bbe3d882ee849309941248551186d0be63d882f88d071ec434142a384ca0a8a134c26504d1055e124826502ad0246132809084ff09943d8824904fd0bde132824905ed138e132824909c50aa612482650f620aa467c43098492099418448cb849209942a88c3085c7099412482e2857f099412482be85ab099412482d484a3099412482508cf7002c33d46a98cc61aa223fc66308fd19d633186748adf198c2b746998f6a1a6234bc7b50d2d0c7e3d9831e86431ecc6aa83208e571ed46c644a38f6a363a12ec72b04ba267a1aec4a3087a0d7411d8008918307f4146826f05f522fe1b489a2917b267c10088b90e3a1472353c16102c607f2225c59d17d22fca139c6ab0d4e085a061c2730895030606189c301811f6e39c87da9177152452585fc91731efc3e08200907f24ac41f48b7932a023c06b48b188920574209431986220c644d748ad80be2662165c3410595200e4cf8d0509b2200a455c99b094e04ac0ef48a190861bdc2f9420b933a056c114820a913f37246e585171b5636ca44ec24904ca0afc2e784ee9137105450d8416910b334465a8cbc900f198c6dc88070d4a19d42b784610ce612fc442489986ca0d7c19b80950dad225e3ad875d040122564c982c3141e1ab42e9489391520fec4d1488d8516220e1a1845588aa0cc233cc6e51331002e1328679111a2ebc443888300152236151800a910f06a45cd47b59b060dd46c2426596c21ed45b08b63110e09944cc48878226265a3dac9a10b122d8a124c24913251ec63d887b5133d1ece3d98992910b38a4166488384d20242306c60d133d1f1e4ce808d045e1f1a437c5cf173921b64898907098921ae4cf853f1056152a1b5c9a509360daa434c8c1117e085a433c7930a8a0e82432cb4101ce2cfa430c145026a08023d4c7a9133d217e01a885b804a008a0e9c1d903a6152220fc441083d10ae465842a8863265c4648585086110ae21589a0832317740c8864c90b313fc29348578a4a0f12033c0670f112156247884f88ea11ca425c15108521052424c295108f0d542cb42858e660a123d3c3a10f4d1dae67e8d131a4a1daa420c42913411c961d082170e4a1e0a41fc8430bc91e963d287829073110c3c847c98f3e1f22308c49d08e50a1e4cb86110afe0a1c51385ea80cb01943c44837884226ba3c2c99d04521e1241ac92f0c9920463088216901b08cc10048099b721a943aa88079b92372c24b8da91b6520164d1812107d20f12401cd0d1003348469b47a19332192c517864c84a32c6c128439f873e0f72191c2130f422662124c323005a09223ffccbd19a11fb66df88c11b8106a65e181a917891fae696831d1a5d1fa6253827105f6284c18347e79b3a36ca3b3c7670f25098e4cf872b1316098a3f2cbc30c4e2f123f1c3590a13036429a833e88a3114428447dd9a5a14346974169830a05a42fe417389d605cc28e47db8e3a18ea3ebc1c1038607f23eac0e70a4d1f463e489970852268439488cb02811f2e3c88a510f251f2628088d10e991f1e4ce82130292081a3e1c18f035612c23decbc30c3e2f123dacc7b04ba31f23d9cd57069635623d8cc7b0e5631f23a9c3e50ea51ebe39488708f5b085410889ae8ae715cc2b847ab86b226523b5c6930d8a1a546a78697063e1daa3d4c7230f06076427547a7842e14cc39187a5944e1e023d1c825099d1e862c289968f2f14ec100478f8ae208023c6c1950ab51e2e6928d3a8f13015c2fb413d8232042409e81428e870a543a14787933a08bc3c2c15b0405021604289ae8efb0e8410b87310f2d1dc61a0832e827f178c09f85e88edb28bc298476b8d36363c3aa8da10eb336dc6e4475786b6165a3aac6a90ade118433982df097e0c123a9c3e3135d10ee21d89a28ea308ac4ca474f97e630223a6c77d14961dfa1f9c53b07e51d1e22087468e9714fc3f741898312193a21dc3e308760f72268c519032a17c2104c99d0406279c10441418ef6) (ReplayFast.packedGroup 6 0xb1419449ff8e52152a390c24b08d11b3639086cc93fb1fac10783179a5a0c5c69749e582e60e8247bcd2d1a5e1fac47b87dc8237046c4f249df8e52147231dc7210e7218ea30fc61f123d23b630f8627042d22f60cb88ec8c93305460f46478c8e192445e44918922213a4ddcd2d062634ba0e8c1db03a212d2110c221040d258626c8d028ce719cc25f447588ea11e44d74931858a21220f9c9bb03e5198e4ef89bb126113ce2798662900f13cc403469592c213cc34a489d93be26ec44e467789e619da333c9610ccd09264dd89df04911a2e4b0868a898f258426341579376055a17bc9bb13be0bda271c9bb13be138a184c9bb0611232e4dd89df11950b8e4dd89df05c50afe4dd82be84a326ec12844ef93be13ba33dc9df0cf5002e4ef800b17ce2ff2230c4f308c112fe27984be93f7258467e49f993be2f924fbc9df17c527d64b08cfe93e7145406a49f184660b3a2a6c73d0c610ea62a683a908a527b64d2847113ea11aa4edc32f13b60cda4adc10b0bf10ebe08985dc81d30894074895a85530d64260408587660214051c3af01460eca13fc9df12c226ec13f86670cde0aa237cc7d70df127ae1fc823d10d10f661ec88e2920b129c48249e78afa1ec22cfc59f055d279608385f88cdf19bc66444f389e6266a2cecc0f0b391e360d5878c93c307c44cd46db82161b6a4efcbd9034e2f6a225cc01181a112a4d6c9a5058a127c2dec9a5135a11a22d1c9091b6d0ad60aa85bc80e7168c2a8405580e60ad402a49d98a261e4a47dc9a1114a23ea4eac7330f25274660a81ef182d273e0f88be9182e2fcc16a4209933a08ac0548208939708ac0a88213011a083231bc1130c6d27261ad808f06610cd60478334938f26ec4ca8b2d10ca0afa4e2c42b082d27061b785b8937f127c2d849bd83e626ee583809d1611071e5fa8c0912dd069e0e381a7133925c603a89709373228466a49b7868226d60478332936707f403982fa935b2864236463f8c7e190410049ab933e0cc41968831059213aa4d4c42f082d269e0ac815d059d0d3e1a78991867a0cc23d9c317104a1eca015c02d00561e02404c4a71011227e13884a7113d1a661578c1f1869014e02981dc86db04a41b642af8d320aba2a8c6990aa10b5e34c82d68d031a6434042798d3209e213fc69904fd0aa634c82a8931f09c423b498d933e24bc28e498b91c207044cd47b38f66083a41cc43f107126264ce822904050f5603a83d4930f04ac1f04985934a24bc3dc85e493070a5422484e09303169c68c497f893e266a4a0c7eb0fba000c2924533874214cc280874c87f30fe4449820e8f0b14444a0427384e62662305c58f0c36182a105c99d041627543c24633978618cc5e2496f98422fa42c6470b8b6e25bc385497d8bd6289c2f4411382262662306c119025e18324bdc9990a7619242ee49798a2218543034977933608ac4bac1e300c207724b9c43f07c125c611581dc92df10bc4cb4905934604ac482496d8dc21bd42ef496b8c8e1924100451f99ba147c66f496980ea0d6417d46999886087462040918d3202444b38bb6812302445e8496797862f144f88bae92c333d41648cf292bf0ae43b8491b9342161439486458b76296428c43bb934612741dd408b82aa022a129c91b04a517ce4d08637149a17ca0d3c6451331068e0d381a3135d25760ad820c928726541ac802691cf2e742a98997179a2f3c0d48baf05d1235e4ce809b042613764ce84dd040d233612088bf9a6e34e42d38d190cd119f633e8c0d18011ec64d0892d0a311a5e4cc892d0e75169604d809d0c1d15de4ca828d06b214d42d244a38aee128a190c32109450bbe1908696855f0abc17742a385462f4234cc09117a5128e251869885ff128c6d142f985f21ec417f8cc691770be466148a185f2330218fcd51063d1bc626c899f0fba18943108598843b1bc410e89928de3265c37889988ed7043c4a1410382061daa42fc8a113411bfe37f89988fb7108446647c5820e235a045c08b10bd1cb647388df117e107238bc75b0fb512a6254871689db13b44ce46fd8c862694322872c8da71f1436945b985161bf22afc9a3093a157a129c00d04a512162418484890f120c243414b8066052a2aac4fd0b710fde6df8dc10aaa0fda131c8bb133d02ae0e180ab058e195a130c26104c5097e12e898b04bd154e132855292b7265403480d683cf079c4cd495981520cca4abc92f0a0925561be837f03f9254e32184ca813f027c2fb494f934a148c23542558a46095241fc9a50f72254441f48cd9342108c4cb8585119a0f324a4cd4f063d250e4a189a0928f1ee44d249438dee160c31b49418c2a18220f3c22b03cd162e01a80d88ae7162c2b940a5813e02940fe409d813a264a49fc99501ae271c06c49378aee1a5a0a5c08b0296216a499c517134524c615f82e309de06a45d74929932a035c4e484d28e5734dc120c72b1a960902408c6151021249624b84d7134519be66e8a0919bd0c2e337830a92430bc468c4483890626621eac9950456035a060c0c113250b566048c1e83e7264c58d82d483d707cc0f589ae81030f5404083dc923f163c46f8605147e182215ec0e301ca0af419f4837884a20da28dc2b3093e146a376c37d0dd90fde1fb89ae8b7316e427b48e19336129c29644e59b7e37041fe84e48b0f)))) (q (q (ReplayFast.packedGroup 6 0x5cc1a589dd13292036061873d12d10c4e4c9899913360b1453882c50e1e1d7c14d829d0e321b8c1898513132a0d641d88863141a22b429d8103101a287a189c43f0e1e110c539836506260ec44ca431386ca1c6421e8435058a1c3c4ca89dd00ea218c1a285ad115a1fd450f86af06262382539c409141a2652538c59706b22652537c3590d5d29b645685ae941b030c16289dd06b220243fc85ac8aaf22b42ab4313844a0c4a4dfc53f14191d663be87cb137e1d620a0c173028213aa0e6c1cf039a1b5a50fc29b147e1b5a451cd37063d052604681488be3230c45185f085b30ae41a08339081a127c15c834106b20ce4357871905b211ca46bc99d02a2235a47fc8bb19a919760e5865c903314443c9474b90321d2a3bec3a10efa14443e548db832e085a3c7c70d0f1d1d662888384885f10ac21784290be214640ca81408d67131c41a87588d5f127c47f419183221acc357828e8db707241c5464983960e2a044c9950112287a2a6c19705a10c164d189510a990b7e16f83048c3b236c2ee41f183e2192230dc61b0c3a26c20a4c21302921b6a535c25105d129a666a8a6599d620d2523c2c5148d19c6167824e8bef01bc2fb447f9b3e36cc6e5856f08fe0b7c3388304889b092c2264a47893611a2338ca370ace37146e384971b2619c235cc66b119902fe06280bf0d7222b439a4a1f80e20362042c085134127e628a8604897f12fc4d049f79a4e34ea4fac02f0a4925be03a893e8ba302842e841b5978606d45e242f581d21d4a0f8cc01133607c417a896e93bf291c5e14681978623b45e244c186aa1302129c013002a094a17cc68105f109e613c82f88d071a04341446184f21a0a16fc46105bd1a2e4fa868a939727d4689483593ea3442151c2a313f1024604889f885af30ec16b4653979e27da255c4ab1335017e4cc85f70ca6017c41a899e935713244d5416982d2267a4dfc36510620ccc4c9808f13292416532899e9007277c4cf463b908a18ea3dbca1f133d1b363db86cc8f8b26fc4cd47b3838a272a3b5c9051345130e217842b0852130c2374543824e1daa081c1010205107e1b4814d0852107a1bcc3790a8515ce2da8572878b0f144d1455186fe1f1208ac11302290a06140880288031ecc2a843ff87fe100419f4a6786821cd21d6c3ad13410ec615c89b6844f26543da8227135d021607180e50f6a021423a83ff0761295e4ca87b5116d182e37a860a9447021406a418f8a2a039c06a4189831e0622509c06f01a1232e465855093f7288c6df48af915e37020f2c1dd009207924eec2c513690abe60f859e81d303a44ca41c79802071a124c249055d1836509860c9387066431a47598d1a349449b8d3b129236a44d189a11b26145c3ac44ef89de15b23d9cbe911950826104899c859b24246ce8db71b6637246e2856f059908260e2820882ff037c07087b282fb05fc4e1817c8fd30d543f448e791ce27da4e7cce913f5218e39a89b48dff218c6c94647867e24fa25fc753097d17064cc82bb0c8e064437f40838106295a25fc47507610bd62778005139e06e2166c47f0ace11842e082f5097e0b321d8c3b113410ede288860887630edc4ee83b08867265403a8a150a2a10ca532c53f1056098a531c48308fa1472219c2fb11aa030c11f83a10f25091e2198479048d1b6e117820c848f0d1410d8246828f051c36d40859342038c0728085067d298639187990f011e4622987908ac724bc4d244d79b7e370426b8407080a158a50aca151329156660a8559182d18c64d188a50e6618c22a1c1470a850cd61ac833494bf0d6447f407b934a0b144d686e3039601ea2dec9a5038a16f2480c075046e24020f8cc01183e25bc52f858683df305460b858703e207bc2d048079292242440349b586b226d250cc2ff1b6d0eb61d98a190759297e3f284ee810b044404241d983b227ea126c99d0136093252eccd1110529061ac8a4094b334b469783138626295e18d89ae923333242cd8918836306c41074a5581420aa2529cc3905ad0fe66df83f91b81294618e87b2949f2f344fb49b3851a26ca185c8f70615291e26f8bc49107339c4fd42838506220a0f9c269012227e45fc859d17ea07cc17484ee948b0b1442341b39a5a34bc4fe831b062606ca520c07105f5288e5118dc0947f028448e467799d61a344fa89371a221a6c6928676947b13bc5fa42758a6a0bec0618274947713bc2c64a399a5a34bc3f587b2855b0d6405482ac946f170425f47b390561eca51acd211467339c4fd8d0c93bf24ac4ef44b58dee12d2518cbc3178a06e411e88ec9233334434a4677923219da517cc35055d28b62778bf5181128ae03a8976944b01d42e847598d3624243ac867694471014203820e94431c8c3154a1f8e5224ac0b949eb9b7e27ac6e04a1d811e22324b0c5110c0d0a066878d21117e258469b406b80d624fa113c2270501150e0e486da8753150c1d44a1b8afe193a50ac075120124ee49d89351361284e515838494230d144d746678cca199a0b4c9990a7e05a43d04a0d9032098a505c72710e126461a6899092a726944978952941308d430147a98f52085a2b4c999127a15a24f0cc1513c2305a03cc20300f2081237fc6ff042d281611580a9040525c64b8899a94070b141a18338875f0edc1d98483075d280605482a88653) (q (ReplayFast.packedGroup 6 0x14e02e805293c7273427443df923226921edc9a307be278c1ed479185360a743eb45ff8dea17fc3c8485f86ca14ac19945818b02217a558c643125a17820b8c7d70bb105be0b8816f0179290e11587d7040507b619f81ed0f690fb61f68a4305b52abe4648997056a2aa2556c6d513492aae321892d0bc9095612a81fc91b322b446c45bd934a0b142de415d82ba2662554c42b082927b6241892d13d925de4ca80a906b20b144cd822b12d21b8c03a802700fe25dc1074aa7949e173c473465582a2171c4ce4353932a03941a980d686cf19541b346c1933a190c3604aa59a321b144a48dab134636544848db713421a9424b82cc95472a4c5174aa18dca211a54fc69b059904864d1820f0a4a048254ecd390481177645686790bb923ae32188ea91eb267432186c1046a078a423c8f5133115ae2b589988f6300f4107478f8b0a1ec2149c293108d0db615a836c8a1314244ca456b8c861b942b5425380e2094a2bec64304021b542be878e94ef26544cd8075046e29dc46a4a9b8e761e3410b4a99933224f44bd86d4952f165c4c94a95851a2022549c9bd04ca2edc52781c695230dfc1be86ac951f268c137837d0ed52a3621583cc951709bc4044a898592023c1a18a22950f265c2db828682cf22b402c826282bf057c0b38262950b20c41a081409507053421c84178846105a3cbc57d0f2d2a0644b86cc93b71c4c4d1470b999222ec38540a18592288c4ed829b014129fe15889b480d7265406f806a91973004465417d82fa265a53ec995165a21941844a7b86d2110420d4a79996a18d21a3c34713251c0639c8700837306e42e7899694ef266c08f85b094eb12ac4cd80750a6929ce356834105620cba538c1a71312266a537c2230b9923764cc892d0c950e0e3ce88dd0f2509161c1824494470d6419949279446268247dc8c90ccd1136117844c8e4f268439388fa83bb01c40ee491b898e1a32458c1a5033d211e04581fc8dd71bac49345698d5a0cba0aec53b0ad100de227813e8047264c01188471162246c01b898306e60574146407d937a280a01bc9a5134224ac01b89988047211c458807d052a268c1b4837f13421ca401148b1908e0a5422488b10826056414645e78c2a179a423c993052a211a534c92f070913fe40b84fe8923124441b4a23927a00da48dc2c51092264a2f4c9990afe17a40cb864e878726841c0c8c90b0a0f3201bc9a11192246a011c4490d5a211c1418455058e0a341a389cd006e008c1e1838108dd284e4d28643125e24622bdc9a1119215ec42683cc9207268c095890286ef08dc1bb4927905e249a27fc81305a2140427f4957934a190c4ab492792c6249c2f7454d8c9e17a409f854c848b09144d849cd82ba2732316c62d04f5281e4cd8237140d15be4438a4e8073265401c8237063d14c66e8856e8243048448144ff89fe14c23abc2950ead283624c89ae935305344d44a079336127409581dc85ab2fcc16a8a2e9407154c2e78a4e863f26541b08a14859b346414086c504820c7c16648af915e36fa4fcc99502ba05640fe80a1142527360ac81fc938f214438b49198a0a296c26548b5932a023c4ca823700ea218e1ac88d49033307c16b47ef914229a2385ccd51a321c2a3bdc33d069a0cca3acc9931636271a3a9cceb0d151c2e65a859b197a33ac34589188ccf1ca43bd46359992166c33346258516280a1a8c33d06a20cca2abc6d71401134e19e8752875b0a3448e437985a2189413d430d86b20b2a16cc75504f5066e28e87ef0562066a126c2b10682091e1ac808f066506ae28a808883370c34328408585161c2a041c9630dce177a03dc99300f6265c04189a108520dbc377819d0336111c21c89a106de10a41238995011e0214269899b06f201bc36b4199846a15120bfc3a1103103d60e4836c80f7265c04189a106de01ec4ce884b053a0a6c0a8824d132501ee4c982c500f6281c522407b82fe020c4d0836f1332110c07a899b10c6265c4d18995011e1cf44d0836f0852266437e835905520ec43af829b053a01ec38c875912a2163c31a88b5032a06ac1d685570216287a07ac08313420dbc4cc80f5090624bc4f6899a81eb265c04189a106de10a44cc824702fe268c221899b093e26540478359101a0b6403a86e3055214d4482875f05360a7403d80f5074208fc2c7833f11aa12c406c8235033227e2431c483125e27b207ac0750a6a1e4c219851501ea288a3acc9bf07421d62387c75f082905fe4c980831342265c12382c5087a10d41b7899b132a023c03a835913ba0aa419e8719097e12441128a56810705fc4cd84410892110c4cc80831326268c39e893d132a08dc4ee8359142a16b428a87f50811020e4c98999127a111c21c808282771e7c3e5813b0f011b8e1628a6e8c771b5c356865681070b1424f8995046e01d44ee8359116e0c041a285ad01c6020a126c99d049609320bfc17f081a0e241c38a5513290c4e49e89be860b3004124417f93260c4c4cd82c514e2110c0bf8a0d068227744ca417f8f5605fc1d8899482ff268c14d82c5053a1b8c421849f0e1e18ec28a8511142a265437b89cd13ba023c18283010b5a05fc06a463b932e235c4cc82c5093e21243af863b0e1e26544ee808f10c616b429d870d101a102443387f5046a10ca538c59706b22652506c70f0e52) (ReplayFast.packedGroup 6 0xf402080d494db005c0078013134a148c4b549cf8c7e0fd2332c883139e19bc332496d92da267a52ec29b0dae1ab402c8656913313ec3c04709868e22644c947078e1226621d3c3a1074e237c28887068c03053430045f1934224ac2f84a3f802a004c51f45078b9a141a523c3a5134919864cb810101fe232427e866093eb26541ac80d684e704c4139446b9a5a20846974437934a1ee44ab42d385a61ee4235431983760c6220bc437082d14b64cd849d0a59276e4cf89db00f5279e11d800893b7097428e42c1829a0dd416084291342210c4ed41dd89560772475c35905860cb231bcbaf0b9e2842285c44b14a505e64d0806302f223e431b42a58a2a0a9420440b1932a0f9c1f4833f06b202c446989f4849f1b7c12743e1886a10f44d7426f93420da428541e38882255413783e08093266c036804903c511761ba84ab08ba13323a2c9e7134119064cc86410e891a1e42188ea8d0b1a14343866f19a90ba64de82e894870b144b4467791421a2466a84c70ced0b564cd8c01038a2fa461582d483e307c45174a2b8dae165a508cbb7149d130652984c118552836515899a93df265415e893e936b0b1440646458c8a2682269c34509a518660dd8619132d0f564ca835907a9269e1128a56931f0ccc1a88a109307023c4ca496b934a1b7c194436b981a308a180ccc90b362972025c9a505660daa024c04900960c02314cbc3178a188c31489b08b4332d44508d931992166c66a86890b41230647088c092a7229c2c784b0921712ac24f85e089cf044c27348dd86522692318c9a3108618c2359c9990c86156a338c671134917b62c285ec860b2fa418245a199d61aca2c3c9d10b42161a316c4430835167e23e82b3093e11ca2c6c09b132509260508be90b1a26f401081c71332167c12489e10b0e00140dc43b9877218b23dac9970dca10c21fac9990dca057215ec2bd07de0fd43da44df978a2f0c60a8c1713c21aac26f48a9932a0b243ab8992913b22a42f9484d8b0a19823e2c99b024a1f123c1c12307b9140e03989e10a051dc625388c08ea3268c21a83e307b51c963af84548d8f265c01587830856139a1c7c49b071d15ce0ad89828a97264c4648573108624b42c2872910e21c941a387bf06860d04363854b08de13f4280896b0dee061446e47258592264c4da89948d8f1ca4464853f0fa61bdc280846e8ae72654363899d13461ee43df82c90f820d6415680a9065a0ccc3af829d05360d1c4648729072a23ec4c984fd059622e436a896b046607f403886510a9e15cc39246c78592161449686430dca1b1c4c98995011e26d45448297068e1d7c4648729072a1e94438879915351b1e3e087bf089e1b9432182c9109a1b5448589930b4a223444b84fd11f6265441889b48a07161c4cd800313a2083a1ffc3ff0f6913060e2899a834f069c321824e883f10ac221841a84fb0a6c1618a968243268c1b48441100a26542818121067e00bc058414b853a052a02ec05d13350526464875080bb05244d186c70da2054413e81c50382070c4d289990dae107c4d0892d098209f44cc81c5134a05244d181c30382054436886c70dae107c4d0892d013a017414b89948983267c02e81c303821b5c04e82c90ee2264a13ec09d0a5e264a13bc27d04ed0e2621c8447135d08361c482ce8293264c04e820d029226520e6c2950981052615481cd029108364ca809d1336266411486d102a22274106865b03861b5c1ac84c9152e267c1648a12913b084c4c941a183fa17344ad4183834204440c148578186263a3c7c9a306d2215a2c0c581042d1d463c789a08cc7136469b40cd8b7e0332330c997089e178a142c3a1050a085a300c44106f6106a274c37f0825123e4d384e888cb1dec4c9446386ae00221c3c48f1419094e4cb8111034205f208bc9a51172254a08ac9a304e21ad2050c89d0cc6265a021c99f0212049c16887b90a9100364ca8389070e1ab415483890dae010c1c386ad06de2684495846508c626d4006825314d9010e1c483870d5a0dbc1bd89a308ca117423187b91092045c11185230ea2010c4cc8927132a02841ac811514a9045e1c483870d5a0dbc23288b90af6265c3008660822b09d4208840b017202ec13b806302f2045c08a4751801a2652300c36f13420dec4d184af1331034628a875101a10a8e1518bc3012209a45ce8b9b13de2f12150c993005a0a822ffc6010bfd285e1a18a848923285c24844ff89fe265a124c2e30491288e521899c85c70b8c54945e985c62a8a1d6c5e9132d05fe087817e801b00341d648d98ebe0cb233cc67911b1280e2148a8c938f254453a4701908a1c024dfc2c91445192632489a48be317c44d046db8db62692467c9bf133d170e52389a48107020c4ce43138626267a1f6c3ed1339133626689a486cf170c1b346eb919e1baa14cc7bf138d022e14c808a86bf0d1c1af40219406239a00cc01d003206e200fc021003e06e255cc4a705f9157e4d1837b0abd2896512899492df25bc4ca4ab7805a02f255ac42908352ace4d184a70a052a86252849503451ce606187390e6e20244d149e98af22a822d4c8df0b52268a4b6c53b00f609744c6494392da267248cc26d02460cfa382c99500ea250a36cc41313d21072273c6d9132d132e4d08843125a1c1202ec9a51232132c4d1837509cd))) (q (ReplayFast.packedGroup 6 0x89411b86e312d20d741c4871902420a3c03f80ad024604a41e3898f052206ec0328457007a083a0b0c4430882180a090c9a306f6126c11286e306ba0e2405683e1135e0f741f183f10e0d03ce057899d0f821efc38640af932a08ac4cd40799a321b144a489091b6e1a941408a9f0cd209046df8dc10fda11fc449830a80c301e445c899b0042265410480f30242266c03c88b9044626543dc835905922a2c36f8075093e243c057899300c22662090c9a3009a1552079c7b3132501e64cd80211226245448787c10f7e01e422789990cc60ef437289930a7e1f4c3ec81890b4a0e8444687a50ebe0aa44ca407991ae264a010c1610042026c4c94021824205840108233132e244c16481cd06660cb42bd836f053a0a6c36b824b10aa16d403c840f13320ef425d8993025a25fc4cd833b13460f7410f822d09a501e603c8203040a03cc143822d13350a1e143833d13250a1e1b78837135e106c21a89a3097626620d0c855034107361ac8994824326544cb891500420b240b089930cc61f4c04d82ad06b223640904161804226744ca80af055226fc32f875f068e04863e087bf132e113c48989151332198c1de86e50a7e1f640c481cc815f023c4c9402191720a1c6648b9b04d202440058997122a243c6a187b91a321f043df82c90b36225c27e802113260e1c0b080af039e155c4ca40af870e058416488b908e602bc090835913290486199832d132a287c05983d5133500866158995165a264c58d808f10ca0d6431289b700f609440508cb511f6340c0108bf5134236545fc859d0cfa1a0c52986891142131c66a8ceb106a34943498937165a09440108cb5132a2194050899d089e30ac6e88cc913322fa40e383d90dca28bc4d18dab0bbe32f424d8497046a334434d88d311060b340908a79175e173c465438785921ee445c8473015e121416480af0ef600341088215070e07144cd4485890a07144cd4485840a01344d1899509360d644a74387932e26642a589a1015e244c1648855070e0f844d1804d0406266c1158994870f266420d87db106e0e1c1ab85cb045a266a239c555132d0a1e143899287b3267402688fc87a725f44cb43898e3218421b6c34305160cc2144c8df12f20a2410b41979332265c372857f0c9e065c2f54287858a212213bc2c512be1c6452e42758aca2662026c04d132907861a38332839b0e843d241a1871220dc20d41398f4a1b1a078c35905950026223800880f720c44ee899280a319ac45f404d8e2e267c0e686b111be266c03a849f0272027415482c506b226d43af871906660a644cc892f009a08c448e870d115a1f1402882990e1a237c09683d309e9014619d81e111c6089411d80510756145406c80b313250146456870d133224bc321809d066608044c98513001a02e405d860710ce11cc35580c90c961e844c78113132e18642118176809b1c5c4cf8999125e190c04e82a905160a64162835906660d1c4cd871905360a743af849f136a1ac446f86d70a4608cc23980f113260d4402682c5013a073438b899f05520a6436b823313260d441ac833313361c6424f829d0a4611cc0788999053626d403a8139108601441ae812911c2078411280c9131e0f843ed841b056a265c3da88610ad5014642184730466267c4cc892f0c860a6446f862f098a18c409681e1019201444cf82b50bf2256c00b848504ee09d2028c9970f6a16143728a9b02ba13e4100404d934201344cd849f058a213c03a835d02520f644708971044a0f8424885c70e420db44cb404d834204b40268051096221b4143842908361e140be807b13b625b412e88610a7e0804530878111da144c48f83a08343266c24f897111c606844cb85b70e4113d627a89930a2602cc3c686028f8b0d644cf8a41060e1ee440d82628f1b08d44fa47859332267c37285b70f0a05a43c687a6850f26644cf89970dca16dc3c28169050e1e9a0d0c2b503411c864cf892f11be1b0414489790f4e243c48881688e2f264c380c34114fd1ac64cd8075013a0aa438c82c50f8a287c1ac8333046e264c05989f489ab00bc26a41cd813a07322a1c299040104e64c989511336241c47984ab013a265403a89990e42211449889dd05520b2c1628a430dc6150c1a3875f133e2414061870111be05fc2198235099e142428a886702721ac4386853b0b81133e4cf823f0036085c52884ce8e03266c4838a5b0e021c5a030c9950d8223d411a88e300c223524a7c99b132a01d41158a0d11a921161ac89948e4326544cd84670392072c1ac8a2a8e2f1c5c4d0851b133d1b3616288b48cc727a44cc4543932a0d6453b44cb927a27fa234c44113510e3e1aa82ca864f0b141c742dd8852053420d42d38e42269212fc8ad00b226344cc41bd9a0a267c33586628277268449688430996085c5268542810f211436681bd0e2d005e0a78113009e042c4cc8a930856249c20d8469029e044c0858a8d152610ac027828b0e5218b414a875f133224f400b800f00262a8c16e8831064e097c09d82670916253c16987b901e2021a4a7c993070a0d142a18843010e253a551c99513ba264a234c07b13361ee41944087890a021c2344a93933224f43948644951b044c0858999127a005c0098729155e1912542c4d1028129d64d282c508e11796255849b0bc9171e2e3841a807b) (q (ReplayFast.packedGroup 6 0x190c3dc8951107e13344d083750b71116660084588a0f09f44438a3c802f005c08244f9876204d45298676881f103c03942a5947a0a9227ac9a506f619c2057cc09015d0c164418304855b267c3dc82ac854b3004604840f054902be34c80af054503ae65e80ea88b328f422c42d7947a13ba075c2d701d5139e4d288b91425034e51d80d289ab1c642cf440f97d228ea09dc9a509360dec23840d5946e37442b3403f821e049c098813a803b266449e80c70f42103c325401b803a006c4ca833f011e135201dc03b007e035219bc2c5066d12165d7823b0612121225ac53d0042248a248c36f06f612d44d0445b84823464400445998120a8a1bbc99506b22852028cd951342014433582411a7a367440343278b4e3464690431981aa266a009c3771335003e009800f029e141a156ca69133d094e02683de8363265c214825282e72f0c5e281b5063206e207accbd055900064ca8459064e11f44cf871d0042264c4cc845b09061d6c1b089a3000201ec5318173115a06c424882b5133603d436b84e68923265c3d283a108ce2674248899a864f0c9c4cd44938852124a193c36113460c9c162837b07120724273c00114aa2652271c99506b2191a265c9b709d512e636b89e28927055444d446788ce265a248c7b3132e07143538a051332119e3728a8688b30a2c4cd800113260d0c22c8467039215a222cc99306860a2c248845913060cba248c361064e268a20ec347066101264cd81c5132a25dc115835900910e1e00786df02090d861b08299133e2654078899286c326540478992862332fc2c841bd933224b434b855b0f86085a028c05103790c3e46f89d8861711044c343078e3e1b4a0a9c1530caa265a155c2750c6e2e72153c5cf14d628ea11dcbaf070d03ae532830b0cde3342013c99500ea009a069c2af0ffd01b6036809b132501b64ca835500ea1cfc01a83d506aa0a54198832d051a196c05b89928083269424f85bc8063268c1388369061e01b4292843f092626541b0803100ea0a5415380410556034c112823b0839029e0e2851a80db01b44d184a7087e09c41b48493022a0a541aa899506ba12444ca8355062203ac18380a70519124620e80e91306264a20ec8370839029e4ca80a70b15121651e886f04f911fe36b884a8893264c15882c913320b0c16289a5133e0b1c4e6899b00ea008c4cb847f046e24bc22482950526104c22e805288ff1f1c4c9427584ea293c329896705d111ce1b2833085472fa41518c0114751196374861c881f087427343f1890624b423643e3914e1bdc168853f07b10f761d6873b042e1bdc5054315949e221c128430f934610fc1ed41a591921eba0d1c1a5061e0c540d143d9933e24f42a443c993361b7c5034379902e186c1bc43c7839214b20bbc997119205da1dec5c910210ec6143844a86c70d8c4f3417789fa05da0e5c84306ea170c4cd8843134a07240e589a5058a0ec4515899287630d644ca422795520f244e241fb867a089a0fcc4ab093a06ea0fbca81040107d64b281f903ee07d40fd84b90d0d09461288a4f0ca6259c535438781b22edc329863706772e74535432984fa28f42e78b9c824319ec090413585020a1c33e844b0269055e06c8156861733b441a430599da272a171cced0d150b6e45d868485af22ec66b42cd91421a12156c8a119ad0a9661082d685473084517429f85462fda148c2a317f1002e151800a812302445fb428781222fe2140c09100150286050856c84fb02845fa4275937a154a132c9bd04c90946128855283c71bec2ff41879192061a00ac01503c509ce1718304849f093c4d2422d893e26d210fc4cb133d079e4cd807503cd082619489a4840b2ac44d2420392a6268a0f0c939118d05260a489a0839b0a7c4d141c7813a11920ddcaab134905fe084817e8367110c15241b1858e28fa0d7c10f04e506263bb87750bc501fe61589bd04ca024403c8aa700fd061e2c286f70e5224f443840f38b6e20442f6407f80fe03ca0bbc9970dca21320b0c359120104de4ca808f1119048633e812081e709e40798a52826b294c13c41218a1609e2079cbf9089503661288264815f278400c86330b0d01fe0058bf90cf901e64ca8b2d10ca055a030c1b3035a06bc52c402180c2264c01087b9059201964ca808f06b2266c24f80750e3225d446a4061932a0d64164859713250086057899d046a1ee44ca83590042244c48a890f059203cc16d809d009a2a5c4c9833313461dec1a2849b06f6019448780af122a08d407982c9132a0d6416d809d03c2008403084290986268409a88b9030e09d2030cdd102261ee44ca8359121e02bc48a823501e6264c1d88d03133a0b6c02689a309360b2454b875f013a0ccc32f8b1b0bbe08744548061165a09444738b9d0042350c3008079132a0d641648a97053a09f436f899a80f303642cd886506b202740f08c2b026a29845d78cc9196a09a40488bf901422fd42ce8a53114233546758835001619f42308689098e346469286931346126c4cc8be9038e19645178c17197a334444186c512920c8403c8635133601cc371896909c601fc51840799b56268c55286670dfe01e206cc8b90466061c36b8a1f051e01c43c480b3017214d406c8177007606c2032ca0300ca26544c98345025a04844cd40658ae222e409b81611336) (ReplayFast.packedGroup 6 0x265411b8075011e01444fa40658472118a028c35d029a1104481841b085a0af2017c995046e02c200fc01f005e16140088843125a006c4cd8993132a08dc03a808f06b222dc1a982cb133e249c2a581a5001222040dd402f932e006c4cd8993132a058411b8075006600bc1ac837f07962a52017c8ab132a01d411b808f13ea0d641ae814d094e110420d842d084627bc0f6826d0615007e4c9802f002201444d0896312ca01e46ca801e805f267c3808994803f006c1b485b90046166c664856b173609a41408cb51ba2350c4cd807f0022264c6158d19132a2cb40b0823700ea023c1ac802f0e02094428a839f116e0d4c6818287003e039c004867d00ca37f42308be90d12112c5f984c714a61a3400a89371a4a34ec4a4890909e636741208d371a4234341808cbd0eb213ba028c051133e264c1a082b1048e2652028c079003626841b484410022264c0288427125e1b943218343051610642d2860f132a26fc129405180f2008c2cd8cc9185632d44c9801113362cb406c8281003626842b58b9b04a20a1c33e84610d12265403a82371ba201fc6ca8d19073e023c1ac88b7003e27441a98be908962fcc52989b90ea6350c16580091a0637f43ac801509de349465e85d1060224dc686805114f201cc51d8c0080f301e44d0407f86d2129c13683e7061501e64cb856b0035014e4cf834105620dbc23e851b09aa072419b8a730dba096417682e0806f057401b83f4809f002c33e8be9053d00be03a80e1005e023c1ac80dc8037264c4ca8a1d002226544c9808f06b20b2c4cf892f133601d411b89f506a6058402786e51346190c4938009003636542c288430a96232439481a50376229443d887d03260674270875f072a06f200dcb2d132600444d1804f132a266c03a8237011e27d407383590596267c01c8079062a0d4c49380091bfa006c03589fb1ba21bac2cd8cb51a06058428a8d43199203646d48c2b1a32014c4b2806509f101e659680d9163601e2032c54108d628e4280879f10b1014e4c980111336265403a8237011e27d41a989a30072013c1ac82cb133e249c0048dfd003601ac4fd8dd10b3624bc0b08d4319922cb406c88651b52190c61584e3048e02dc05a8b1b00fe01e4344831518020ec4529870b015e259c0c9819d08b21d645cd842905ba060c1ba890b11a9002604783590596267c071823713ba0b14154800d00120d140598719053619744e681a0809f26544c98a1d0022268c04a8dd11326265c4ca808f06b20b2c681814b133605846a1851710862cb406c8281173a0944143867d029a06a403a8237007236a46158cb508c2051c6fe813b05920a340dd83b1024a12ac3ac8a530b62014c22c804f0b8610a403282dc8277264c008899b134602540a38dfd18562cb406c8281173a0944143867d196a11846e88997132a023c1ac82cb133e1ca4681806b00ea08dc4fa8d43108624b40a6886500723464123804b065a096c05b80b50ebe2c6c13e859d14a616846968d2f0a9e04ea0a3c997132a023c1ac82cb133e1ca40358075046e27d4421892d029a00844ee849f0d9a1b8c162807b11b2241429c80b7016a06c409dc42f02f102564cb89a10852264c0a68995133605840a5804b058e0a342e68147009e106c032c18b02f9012e4ca823700ea023c1a989f5132e05340d88247116a0d1405b80b515421c5200accb51992166c3f7401180ca025412a899f009626842c289a5056604ec241899b0db6126c4c982770d5a26840958011151e00540e5889c84ab01944cd89a5012a0b1436d864904aa269404a899b058a192436d813b0256126c19c84b9002200541cc86ec84ab249c54784b8812b02544d289930c4a265208fcb1b14f902564d18065134a264c4cd82551342249c2c288c9133e0acc53683410b1609dc04c80950656148c37e89ed0c8a177412e811f05c909564d2899b093e32d46d480651bfe264c615836f04aa2fa44cf867b004633242cd8d43058a26b419c8a750b2e11e41ac8357069a2cac06c80910cfa11843448dd10dde10a4210838d07262e6c0f58d951b7e0944260870b05a90ce64d28719135903c604780f084ab269415984da823f0bb412a4065932a265c4d28993058a023c1ac899b093e25bc11b807500121b3429a8065023e0ce454181df068a07b2057c265176e15bc1848507015d002625280088747103c53c410783fa148c0838104871b0e8c1c684708ba33464348868d1a4a136468180ea8b3f1504235859e8b87332465e8cd1059a26e42638d931a32166c34a45bd932a01d41ac85d08a07140c53c45b58742275410b459f8c361bc22c8c35912b115f666488ff0af9138e16282c914250e7e4ca808f09c50e461c8839e83b332fc66881d8835f305c0d78c148b170b2c04a8a2a87d723241f589a28b0f267c168856487d706941e683eb06d2240a1cbc9a314f60da41cb89028afb166c532457b8bf6144c2be456b88820da416e43f5927a1b942c283f50e7615aa2b7c56f04e915c64c9899b0a2a0582260c287089613020cfc441029a067a2b6c75f0ba515ae38181868ad30e84315456795320f322b2c53b0f76098a0ebc5f303ae2a6a0f2c1e51161156e4d28951130905860b0899489930a5426444ef89de0a8a2a9c6651a1915265db8314831b06344e1452d8c862692285c9a5125e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee17f869c8273242434e412b921236e2092cd271a79041e6928690820b349469e400b801619fa07fc2810cf903ce005867c81bb37f435440cd9bfa19d2065cdfd0ce5031e6ff86a8817b37fc33940b5868e0cca03fc9d300fd02c64eb81fa80c7018c4cc40af86ea1242052c3e3133d028637280f2812b142c008408790260de2040c37b071101e62b2899e80d703fc0bb405d894a0d8a028c3c71335011e050804584ea09f201bc99500ea2acc1cf403386720aa2017c33b08b100b60ab8a4e803b131c34740138026265200dc6d50e89005e1e9813f11b5004e4cd8011011e08dc02e893d006e05340a58729002e269432187b9107e268c220812b006615ac03c803700ba005c00889a50c8620fc4d180330ad6266c09587b90e52052c49e82370ebe0a54183805106ea0dfc4aa86f308ba102c4c2823100de004c0ef8047008a01ac2bd8011060e1c344b189650c861ca449e801d118600444a2899b13460d7409584410f721ca449e808f00361ee449e879f0752114c3b486e10e961acc2c183c080371e543e580c30fee0f5c2d68333025608dc06080e701960af40cf821b03c617d40b781390aba1b8400d401d8e8a13440fb802f0a7e1aac00e80c7005a1adc27b40518022266c02e8037002e2694321883f00a2268a03cc2c10e2613a44e2898512aa0adc3a284d103ba08c418980470ae201ac3ab802f03ed01ae1b287090fe2132a00dc6a30c79005e008899b011e08dc01b8017029608341bd85710a4601bc32e89a300d61d5c25b40178022266c03c80370036052c02e8017059e0d642cb4079803600dc38989a2803700dc4cd805d029608dc0478011052a006c2b8873d002e1b5c167806f0cba01ac46f840880d70d9442f80698166035a00dc03713460a6c0a58441133604ac24e8081003500de02e8037134a265c2c286e50cc2266c0088643107e2a644d180110f72161449e81f907d500de4cb88c900ba1ca42c2893d006e0dd41b78518806f01740088069010e00da034c06b132e1614372866100ba266c00889a300f216dc2478068806f265c2c286e50cc218fc464803680d3265c46486e50b0a04fc4d184410776030c49e855f0e5200440d3873b075a153403488690ad101e649e89a30882157c24e812b11921ca43af8719053a0a6c1ca825700f20ae41678313070e21a41c8858880f3161449e89a3093a0e2c54c83ea80d701744cb806b1382249a035c9a306f6023c02e899700460d0c145847311921614372899b134611042db83bb0bc615c4061876f0eca1e52034c13f0e760eb410b405d8e02267a019c28b08d100be3ae83c1074200ca00fc8c30c71006e4cd8237093a04ac0a6844107921b7c034806f03ca041c47840178392005a008c01b003e0dec4d2836913420dd44ca8011132603c42598148802300444cb801b003e0dfc1be8995014a08bc2208359005e264c0a5806b12aa0a34038865113ea0d644cb815b0b2e16442058345016a068c0bd401f932a00444c989a3003e267c02e8927132e026c025814b0df2266a02ec01b06e60dc400889930136056c4ca899b0b7a0f54146807e803f265407889928037025400d80790b0a1b9400f88c900ba198405789930e022652057c567133d017602e80111326084c05784410136006c03c809502b60d0433c80bd02ea106a02ec01100ba006c03c88c9012a1614372801f133e0f3416085710ebe033454c40af8022264c04d8079003e268c493899f0f560b2a04ac011134a0b14468899a80f3265400880a900960d644cb899b144a1be44c9404b853623aa00fc01b0022056c00f89a31336129c1cb401f803601e44cf893d132600442c680950d9e1b2435d899b003e210c02589970b0a232409f83dc812b266c00d8079133e24f400f8643108612d404a80111336264c2c6804a812b265c3728585034a198443f84bd00c501e64c980f1132901962108439083500ce27d877e8037004401989a300360a743a3401b802226844cd801b132600cc4d184a708820194095843b12060f942c6876b151e08a43eb895d0f5a0d340e382c705e62302019c0110b1a264c4cd801b0da200440ad899507aa05840788033133e138c03f401b8022006c4d18079053a1d1a03cc0111342266c00d89a3151e264c253890307ca04ac21d844100ca1dac114858d0fae25743d6834d0ef60b1c17988c0809714bc3c8884a8037006c03c899f002226842c689931336056c4ca83d502c21454019804b0dca01fc161828d0fae08cc082865b022602dc0318725019901fe1ac832d048e0a6c05b8170809726540b08033132e012c16186f880f3264c380899480c724bc14c897b040100be25085ca8037268400d8992803f0104008401b932a00442c689a5058a1dec0ad8a01048e0a6c14e8345089a0b4c125821109320682008c9930022267c38089948023018c4cd801f0036129c008892f005e0dd41b489a10b0a0faa017c01100c600bc2c2801f1336006c2538079125e1b943308a9907d500be4cd801f1342264c00d84a71206260c0174079802224bc031801f1336006c253807906ea0da44d0858507d501e600f899b003601444c940639326266c00d801f094e2a3c03c837f1522265c0a689950b7a08dc03a8359051a27d446a8597048e02d420580b700c501e64cb89931336006c00f8051894e) (ReplayFast.packedGroup 6 0x82e4ca8b2d10ca0bda103c9a30a4a0da43c7891907b506c64cf87e50c5224d41c2415d932e140430a876d02ba265a0d2cbe90471028628080a0832f2cb411d8baf14fa06c44378a2c82bb14042f340a38b36028a0adc9a31b5600c424b80a319921ffa0acc59f076e1f72058c7e50c1a1a02051cd19060a041c058894901d204146818a34812b166c519406584762ebc4cb8b9b0b9e29ac5164039813622344cd800902b6026c04a820b03861b5c1148207043a235c4cb8039134a29c40ac899f125e01942a5832308aa0246464872902ba0d2c2d6846f0a0213f436a81a503b62a6a032c03904aa05644cd800902b6026c04a820b03861b5c4d084e1088236a421c84471b2a332446b8b9b04d2065c6168cb508c2166c3448be90452081c0518c011a06350c2cd8cb5199209a404882151322296427281eb06d609d4529874f002a1a6400e87ff00ca02c212ac99b0012235c4cb8039134a05644cf85730e8626841ba8380816324dc058425393ee0c9c0924159932a0d040ac42518a02149a0ebc9a10b0a10c4464850103ad04e636189568163168c09c80b0833f25245198250819b0794690878b126e1cac451812b033d02c60fd80cd0161067e0ab813b1b52125c0cf42519a421cac1908156829b07ec065413b827605320abca190d42037416f80cb03f608340ab87e6829b03740fd814c849b2524125c5a303f5055e0ab8d9481e70a7c0794249852203ca120c03305210846108829084730b5c15140d38f1604146968d2f0fd6348441589df01a628ca0cbcbe9032d07b61888552835306a451941dd83ba26040f642378c52209c3404177999205da117c4971b521f9a043c2d10c42021a008c2bf005a11641398c2d00222eba112c265005a0a1c2258c01057e06c4110c2a509be2062019c26500660522108c23b01b21522106cdcb0a6103366e480cc83f7372429840c79ba2031a06ecdd101b907e66e88592820f1d4c08341ed85c6041a0f2c4c7020d078e3a9868c83bb0b8c3474045808a16720ecca3d0b3901664568059108e267a080cab71325011e0ec804680270b14009406b820201aa0ecc02d0651051e17c8146824304840a341b597862f140da85468343121418481a0839f184c30b83bc805b00b40a441c18382070c23f41cb82fe1e9a0e4c57506cd071e2bf87a681db210444d40e99a3213643c540d7932a1394074822501da035a0dec2490fca09ca0ddc44500b906ce4cf892b0b5506c60228c08835311643ff41a3933e09ec0d1404789de173c26f8b9d008d069e46f8dc1124a21d40bf41a3927617f20d0cc0903e1067e28b89a082af055c6c9419d8ebe0cb2077cd210b3628ca076cdbf1b820ff44fd840301da03ba0cdc35b0991065e04880fe83270b243dc889e83171bec37a859881df03bc4d7418386b2066a0bdc6d7113505de0ec8d0c82eb12ac24f853c82e31fac1fc416f91be0eac2a140a9932a08ac054870482c314841f0841a82b30ac42c84157892e24ca0a4c265055504fe148844a81b7340c00a40b181960b7a051c211044102564ce81c1131101960328948811b32f44a48cd100cb28cc4fb4047808e1a62031ca5904861662019c03304e900e6004899d132a0234117839d0f0e073c2ab4037932e018c462827a8067221c508402d84a2221c016401385361c6431d4009933600e40048011006e26944a88033002602544ca808f00ca174c3dc892f0146233c32189850582265c37283750dde10ac42988510e7a266c0b0851511be10243fa8079089e225c09f853280cb00441788064814709344ca40658026265404783590659018e4cb84ff0afe0ee41e94033933e09344ca4013802200dc00489a512a2190c4cd80131342036c4c283750066265c0b782dc8067004c4d0899b006e004400489a512a2036c321898506ea00cc0b782dc80671b944cd8995006e004400489a512a2036c3dc8643130a214c4978701119e00cc031857f02ad018e4ca82370e7a0a2c14e875f0742056403183a106ea1cf4316841f10e61f240a4853280c71e4c28a837680671b9401b8009134a0044321895101b6261442980330afe055a019c0330022217c1a28995011e0d7c1458009134a036c3dc892f0ebe0a6c1b28643006e25444c28701119e0dd439e899b002626841d083850a661e9428087c904ba018c08985d5014601944ca8237011e27344fc806f0a2a1f5449f406580ca107c20d80b10f25018e06d875f00662654047835f0516004400489a50f7224bc321803712a2261438088cf0a660e141d086e510a60dd439e8063002200cc00489a501b62654047835f0f7224bc38083850dca054c1df4063883e1e4c287806282df06740b0415982b20a320abc13f0b7e018a06dc9950e02267a019c011006e00244d289510c86266c4ca8033130a10dc3dc892f06ea25944b181570dca1c04467875f02c2145406d83a914360e820abc009134a004401b89510066190c4c283750e7a266c4ca8237002626844cb82dd03660dda019c9950e02267a004c2c50066004c4d08995011e266c1a88359001225ba019c0131342266c4ca808f006502c622385150161053606582de82971a8409c84971b5104ae6ce812a82930b4410b8a4b0c5500de00989a1134611041b480371335051e664859b0d1100de4028036827f265c1d68a27032d)) (q (ReplayFast.packedGroup 6 0x20438c89dd068a0d441ae81a3133a190c02884ed132e12741bd8129029e058406488e880a30b1411a8995011e27741ac807500d2014451540fd8012266207dc0fd01f6269a0e0c2f50a49009e11a80268133055404c885a805b265459688650059036e2cd8cc9196a34644dc81e3020e136406d415182a2070441186288383054411b41b9933200444c941b383b607542dd41b18e9a15b43bc41a3932600444cc419f8886104a004c0091325063e158884883070d1c1a0816f82de267a0c0c9e50f4905be4d08729150901566648054816f28e44f580b682c729e40924055996a1a2402a415d858e16cc4aa841a82b7255415a841e82a3207440f8680828b05144ca830d100505360788d03011e15f40758143850632d2004c011001226720a0c253122d028608c88c9014104e64cb85010f69045e0cb81f082032c6c53e845881df265c5cd82690c6e173c5d78c2b05d21162074c1fb045e0832072c9db0b8d038e4ca8011133a00242cc818b0b3e01bc370869f0c0e063c31e40d5932e0f4c2568823039d034e3de81b081a32ebc10e4095980233243a781f10ffe0252054c0e90151033e0fc80d505bd02de3c5869b129203742d1814d05bd02c64ca808f10c502ae697859f03162094415891f0e3502a63ff80ee814f08d40a140a38f46267a024c99f009202c2037c7dd0de22582034c65d00de01a204fc36506d9026e4d183e90f0502460ae87a880ff267c010892f119e0e843be87cb0a22144c1568587040227c41af406d8daa07da032c3831361017e28a87e31329012641686288017166c00a8cb5199226e45d7800b08c21a24083823b14d61d3c069869912921ffc1908157009228cc6968d2f0fd6348441589df1476009202cc75f08a901563ff80498b36246c00a878b033d00960dc89810e5500464cd8011004a1ecc4ca4041932e12bc0358214804b01244cb80251336004402a899f0082249a02ac99b00b20a7402a40598136257a024c99b00da00944cb84bb002202dc026864313360d842338555040201240538643132e1b944d0892d1086075a024c99f125e008429d83f304c600e4162849f009100e646f873d0b0e1fcc2888408804b00444cd80250f662652012c99b00da00444cd89a3038a0dec46e825b133600444d1849d058a017c0244011802201b44cd4011816e26944cd809b007209d44cf892f00b200441098151132a0d6403a804b0cb6176406881c30fae28ac36b8223004a0b2444a84e30d761b0c367834902de14ec4bd85c10226175c3138180802302dc4d28275133e01646a181a30532166c65a8139199200e45d7804f1336026c4cb8b9b0b9e249c1348a11027e1a0c3448011134a265c25d86e5133e24bc321884304ae01ac2a5811702be0804368853680233654008899b013626541ea809f04560d6403a835d01ca038c4c58065053a01fa032c99b094e226c2708837079e0f4455c80cf03bd00466d4899510ca08ac1ac8b2d0152234c53589fb054a028c58d801080b3266c04d89a300b2084c0a8806500b2054410989a31336026c0488369038217644ca4091834609d44cf872900b2054410989a302722694497899b013626541ac80750cb617640e186d70ee20a5c44d85d3044610ac26181830a76040436a84d1003501964d08369038217644ca401b8696267c394892f14ce050429d801a80b3266c09c89a3094e068c2cd8cb5199202dc01c8baf009e300404d89971736173c1348a11027e1a0c34480650346265c05b86e51346269413a899f125e190c4cd854b0b0a265411580751316024436b80590155024604d809108a901964d08d95132a08ac1ac807513162cb405483d506a6234c0328a6b040e0a9421a89b902b6266c03a822b02c607fc506857682b72fa451d815b053a01fa0adc9a306ba166c65a889b084a07ac1578d4302b501fe146807e8347026c4464139934a09d44cf892f016e190c4cd809b00721ee40d98951107e156c1ef813913420dd436886cf132a068c1098151038217620d1c8df133e24bc4cb846712f215540d141b384ea26944cd809b1346017c109815103ce09d44d2805f02a2084c4cd809b03660a6c14e87d70bb226520d9c9a504ea017c0a8899f0f7202dc321899b013626541ac80750ba603440d987f50ff61fe44c282770811079e4d08369038217644ca41a38b0e0e9202fc99f0f7224bc467899b134602dc321809b132e119c37286eb074209443af829b053a1f5c4ca822b06b201d40f3898b01a21b5c14687cb0eaa02ac02f833311ca22b40b386a30696204c0d14251933e1ee449788cf08ce0e844cb809b132a0f541ac807501ce174c06882ad0c2a094213bc37508f509d638089948413268c42b820884b71c044ca420990721ad200dc75d0036225a02ac9a5038a082402a852284af265c421825b086102de04d899b04ae02dc14d829d1446265205bc99b0136095c26e8455016e0f520dcc72b153a34b40dc8d2e84b714040c342598b0a024212bc99b013f26540b1809b0e220f540258075048e1a9c3eb80b3013d06e618b8669104a140a0d4c7bd0161041668c878b020a1fac18b8d21037206a2080c8ad0201095608e83c484531fec68c41259a06267c33581251292128c4668156814733244dc87ff014508764cb8b9b054d08564e7820081df346468180ef0209) (q (ReplayFast.packedGroup 6 0x7344cf85630022267439484af10d602b428985b483ab00446158cb500122ebc02784611802268c4ce852d039a267c2ad8d19019e237c6d485631a06166c26685e1098a027403280690b2a080418787990ab20524120836b14a6015434c8be90e9d07364c98995011e0c320e4cd951342268c6d584970361071e5cd82e8838b01d41ac85348353332465a80db015224dc0d441b18d3606c20d4c69b035106c612580008353093400040fb83f6000207cc1b11325017e02f8992807300e403c40f78352267a077c0f901ee03ea058c0b11325004e0b080131325028608480a081bb004400480ee818f00240a440018002031c06e41c385a2143417e41c18866264a023c047133106fe112899881330a7404c41b7878626920d5c0111285068e00886c11349020e0088083134900fe01f89a4826f04dc4c9419583da03320c9c5370401000600082de81e70d9419840118022264a065cbe9133200245d780f2817b2fa44cc8009175e0a7a000c0cb000202f2006c00d1349031e00080c6831b07244d24183832626920c0c0010671059e00084f482cb17c44d24161800229b20adc001049d0516000846c825b11744d2411b800225aa089c203134904362a589a48087010c4d241039406269207ec9c7134903c612289a481cb1bac4d240cf85322692064c803134902ce08189a4815b22e44d240a58a722692051c4bb1349027e4a289a4813b1f044d24091852e2692044c94d134902064a589a480ff1efc4d2407d90862692036c92d134901a64b189a480cb25944d2405794922692029c85313490146295809e808336540664021851a0cd2006c9a1108624ac46487b70e4e1602003c99f0e4613c40ed882d09d500064cd800d00a200044d18007037226741b08041133100364ca800700a2264c394802100ae0b1403480570e321d7c003805113261ca400680531256008400089a31086053c08d80650dc6277403d822d0a721edc18e842f11f218b408682e7096101a636b865d00f6097a032c14f052a1c643af800700a21ca400680531256008400089a310861cf403285f91332044c08680a5140618b40bf4065825a073202bc993011e0aa2006c051001a264a029c993068227744ca4051932a267c15c89930682091a003c0071329013603e8baf18560ba411c40079326266404780090372267432180011346001c4a889a11262014c07882c506b20aa41b08021125e236414e873d11be01fc2c787c3031a0734258891f121a06542898641036d001e4d0836f132606e44ce8001134626544cc893100a603c403d8361000e008449785b70e1a265c29d842901c9001e03a849f1326268400089a30012014c078807b11be1b8c1628359011e08b4010892f120a028c46c817f042e133c2c788d500be2822000c00113260a545224001932a00040d18999132601444cb86c1121a26743218069133e24bc37281d70b6e119c01082c500ae02743bd888d06f60d744ee835900f60d1412c819d02d2060404887a704ba10ac00183bf022607041d9400180d2267c01081a3133a015c04e80fd1326266402882c5093a26541ac8075055201ec0ce87190002110c0038057013a264c4ca82a9000210d4162808113ba0d1403a835906ba1dec07d8474800f26843a480890a7601b438687390205000607e899313320b140d1899d00ae02744ca82a901020d640ce89dd068a01a44cf807b00ea0d7449780210ef6223402680510c8612741bd8001013a17142e3842b0852060c4d081450da90006041800101f602244d0809b000e11d42698751078a09b4096833f13e6180a000c1a3133a015c04e8993133226541548719053a0b141ac819d00d2267c03d804b13ba24bc010888d00a2190c24e808300022394514800713421d2429c88ad00ca195c4a1815b121a060a000c1a3133a015c04e80fd132626644ca82a90e320b141ac819d00d2267c03d804b00ea24bc010888d00a2190c24e837b00da2684214800108362e7415a86e512f205a42fb81c700b5000613481a3133a015c04e80fd132626644ca82a90e320a741628359033a27741a2804b06ba01a44cf892f0042340c2cd8cc918562ebc5f480f3111a32d42308689009a36ac3bd8051053e350c24e837b092e000421488550136106c0da82b5142217dc22588ad0166294c2d789b9002a365417482390ffe0774519893704a61a6c4a485a303f6033c6e287e7015a06ac2a240ad933e23dc03f845a8113264c4cc899506b227741a2835d00ea015c07d82c5013a0aa4040871900d2267c03d804b00421dec1bd87490a7222b43fa86570dc60ad40568160800f28a447281a3133a015c04e8993133226541548719058a0d640ce8069133e01ec02589dd06ba24bc0108643093a0dec21485a9056a17dc456816704be16bc032825d000e1b8426983ae80db0d644cf89930e921edc456853b037e287c28a851304661544036850880d3264c380899480af26544cc899301e2267c4978021011e0aa438c829d13ba0d141a382c506a2012c03a835906ba068c4ce864300a213b44cb849d06f603ec0348a1f03fa22b402b80b30462097c0b3808914ce276c12e871d134212fc386842909a6090c1f6845f0106106c13783b312ca1b840b2827b08ae14d43d8406585b2290c37180c310522084032406993262664162808f0552) (ReplayFast.packedGroup 6 0x23c46f8da91a862194681859b0ab6133468c899b06b2025c59681db00ee00bc04c845909121b5c214810b00aa20f40be846b0b3e024c01d85290a2228e2017c41d082a2aa4214816e803f264c0048baf173a00444ce899f1426019403485630a76098c0a8886518562cb458d85e8803300444ce89a3039a267c0058a1300d201940238993011e033c00488df1b52158c2968d431a0630ac2cd8baf1992006400f89a300fa26842148053008e264c047875f0e1e225c11888eb0569007e4d1807d134207344cf800b1326023c6d485631a86219400f88cf034e22340088c2b00122ebc596823b027e294c0e6899f0b4e092403e8d951a06166c6648cb508c21a2400a801d126e1a6c00081fb0b4625244fb8a330ffe2c6c02e401f965a268c0058993011e36a46a188651a3228741ac801f00fa26840e6899f0ac624140d3859b199200446158009175e2cb411d8249196a1184344807d1b2a07346818b1b027e01745298082803f34b403e8d95039a340c2cd8cc9002230ac0048baf0476092465a84610d12246c49b89a1133a267c509806900ca158c4cd813f14a600543c589490b46052c00081fb1b7e37040d388b310ee101c202823d0a7e083c1318027005e0a3a00cc55b1336133468c84ab009e28741ac88ef196a118434480970032030c399887d05fa37044828b2d0d02036411d83b114a600540ed845900aa06a42cf80e31b2a1e7400f40198b3633240088c2b00122ebc0278cb508c21a240e6899f133a268c1ac8d19142601a40328993011e237c6d488651a062cb406c823b0762294c06d801502fe00640088c2b00122cb411d80d90762294c5d7804f196a118460089a3039a267c46f8da91a06166c4c9811316361f7405540199b2a24dc07d89a103b6041422c89490032168c05b40fb839a340c00a859b19921a2468c88df133e264c02a81a9115e038a05bc4d7029603ea055c19714fa07c402a4099839a340c00a899f00122ebc4d08d93124e145c5ce8b1b04e606a204bc99f0ebe1d740ce841d0b661c3c214810313421e5c3a440838afa06a2005c993039a267c00889a3011e36a46a188651a0630ac2cd8009175e33244a38091151234643af81d7196a09242308689001601f44d08d95163604fc02e8a5300aa15f40d48d2d1a5e20ac0d3400b839a267c4d18011133a158c296899b012e07344cf89a3019e00444ce809d0e1a237c4cd8993011e02443af89bf06960c944a382c90ac614b403486e7010617bc0ba823514be20340e0800b0ece153c4d24097812e019404085e0812f004461581cd133e264c5448cb500122ebc4ce89a3013a075c1248461019e1c3404780910ebe26fc1a589471a3236a46a188651a06166c04b858f0b2a04fc1008a531636026428988df1a5a34bc03780ab0fba1f3444c409980ba015204bc011185607344cf8993151232d40048baf133a268c04e81d7049211844a380cf0e1a346446f8da91a862194681859b03b6002c304859f180204fc5298b1b022e015202ecc01002230ac004899303b6045a005cb2d039a267c00889a31326023c04889bf064a251c68c8a89013a033c6d48d4310ca340c61580090a2a144428983190402038405181ef16362e740df8be91802002a023c993039a267c008899d134614b41ba855b143a32d4004808f06b2346446f8da90ac6350c4328d031856166c5d78cc9008e0b2416384e3099a0194034804f08c21a2402e853b04c6054459680d904760ec4529801501b6025c1ac808f1a8614542888319013203842e689a11b2624dc05b4097839e163c447840903d2024c41d8481025e00bc04b810900ee0fcc36581d0812f00446158009165a08ec06c83b114a632d45d7804f08c207344cf8da91a06166c4c987dd0202015202ec9a3039a267c067805d002226740c6803f14de080202ecd03002230ac0048baf133a075c09f8a53002a1c342cd8cc9196a013c23086890a5a0dd42ad8d1911be36a46a181db00ba12bc2ca8d9502b203345f4809480bb07346818011185600245d7813f14a600542cd8cc9196a013c23086891802350c4c982011636088c0cb85cd03e226846c985170351011e0e6899f002226744d1852d06ea156c1ac8993143a3464067800911be36a46a18d031856165c14e8047035e063401f85cd04622fa405e870d03ae08042258c010a26294c5968561173a002a023c1cd133e00444ce89a30a5a0dd42ad83591326165c206808f06660d141a88a1d196a00244778d19019e237c6d485631a86340c615859b175e011c061830305f612ac04b812d0bc2027403280690e1a266c02e81b503ae0924230813f14a603bc0ed898f08b2090c0718054808f264c0e6899f002226744d1852d06ea156c1ac808f06660d142cb840d133601744328d43143a067446f817f0fba075407e84ab14be05cc68c8be9017a00446158cb500122ebc0278461180207346d48d030b36264c58d8b2d14fa065c0a4804703b2088402a41d18d7e0d22097c1cd133e237c08c812f0576074c39185b50ec61d8407c41cf802226740348065134614b40e6899f0ab6346446f8da903a20774017c0111856002411d80d90762294c0e6899f02a232d45d7804f08c2340c2cd859f039e00bc02a41dd8022267400486050d7a18220edc009175e264c58d8a7c83af2ebc01940ad91be)))) (q (q (ReplayFast.packedGroup 6 0x2cb453e81d914a6005400e802f0856264c0478011133a1b9405086150bb62684293872d0b52039c14d814f02d605b406281fd00b6264a017cb9d0bd21ffc519812514f22fa44654005842e0b441c283c1000a1c8c3988263068e0d7c31588ad01820cfc1fd880b130a0dd401d401f803e08c429d858700f2031c2888b2d007e2cb400481cd133e00444ce8563119e350c5d78993008e055414e8493033e26841ba80a10e6a133458d8b9d01e606fc53e802f0071011e22185110742255436c875f0dae266c3fa8208807f1f2c3af803f002230ac65a8009175e092423087e5039a267c29d8d03133a166c050873516362e74198832f03e617a44908a5300a900fe4d08429113623ac15a401f932600245d7801f163629f200fc009175e031c14880111856007c529844a803f004400f8019132607344cf899d011e001c2968d43005e26141ba8aad134210a41ac804680770954146402f839a340c2cd8cc9002230ac65a8009175e031c12484610d12267c2d38015003a1d7c2b188cf1b56264c044809f005e11643ff8055146608a44fb84551292029425181c8805f267c024882f01ed007e00c801f101600e200fc009005e28a400c81cd133e158c46785a7002226740038cb50a5a350c6818c2b0b362ebc6648985155a365401d81cd0022110c00488e51326023c0038cb50016340c615859b175e33244198b2d0476084400f801514a6112a00fc011185600245d78b2d04760924230868906ca2674296899f130a2ab44d0842906ea1b6414e8d950ac6141403485a71a86340c4c9801d126e07244a4815d016a034c58d8a7d003d00ee1e087e50066092414884610d1200ec0048baf13262c6c53e403b83b2294c00a801d126e072400f8948807307344cf8563119e0e844078476805f00640e6899f0ac6233c1d089930022267404785a7000e32d42968d431a0630ac2cd8009175e33243e5877d165a144411d821105a20e141248263068e2c6c23088ad14fa1a2406080df13be07645298015003a202c4c28aad1b2a24dc0e4801f1291006600480071b56264c5d78019163629f200ccc01039a340c2cd8cc9002230ac65a8009175e1ef4019824908c21a244cf85a70032294c00a801d035e350c22c87ff14660e8c092401f93ee28cc0d287fe803300245d78033027d001e0058011133a264c0478007031a00fc21483690032014c3af88970e1e08c447582b48033002c01f8369085200444ce899b031a08fc0988127021e07344cf85630032264c0478a13019e237c1ac804b11de129c023801f0012054c2d9805f0382029c3c9401f9136106c14e83cf05fa26cc085801f0a2a144c18c820101c214ec5288262803f00242c78131024e237c008899d1326077430f881102f9001e0e6800b1326023c1ac80070ebe01640ce85b31136089c00d4007802226740e6899f0ac6002c00c803b003e00e40af8d030b36332465a8a1300ca01a40038033005e1ffc5198c2b00122ebc12484610d120a444c983a7163629f40ec8a53002a02140f480931076120403b40538022267429681cd133e156c43c858f0ac60064509806900ca014c4cf8011133a002429d80791026205c30d819080a700444ce852d039a267c2ad839b019e002446f870d148e182c289830f0eaa22f43cd827b01e1011e0ce85b30e1d006e214801a807307344cf856300222674296855b0072014a00fc1cd001600ec008899d133e158c00c8d030b36332465a8a1300ca01a40038033005e1ffc5198c2b00122ebc12484610d120a442968047012e0734005803b008e00444ce899f0ac600644c9808f1426019446f805d01320d6429d87e10fbe007c1b4808302fe0e9c18781cb0f0207a40498451054102660e6800b0076011c0048011133a266c681859b199232d44cf8563142601940348019000e00cc01787ff146630ac5d7824908c21a241488993011e237c68c835911de129c2258a53002a02646a18d03133e046415d87dd038602d406683cb079e16cc55a8d928133085c0bf875f00b2067439a85b301d9025e131853b03b607645298015010a156c029c053148e225c1874085801600444ce81cd133e158c00c899304c614ec00f83691a5e023c46f8d431a0634641ac80cd010636540bf82848107267c067875d148e025a02ec011133a01a403288df0a5a156c1688087111614440ee401b9342006c4d24047802226744cd81cd133e158c00580191426033c29688cf120a14fc131835911de06143288ab9058e0f2c1e786d90ebe1b5c326830f04661adc0c9403b802226744cf8a1300d201942b1852d0f3a0e841d4853f04c61724370864c806700245d78032800f267c5e18bc50f7a054431182630a7e1a041d08007144100be0088c2b00122ebc4c98b1b14fa116200fc1cd133e033c008899d134200fc25783a1112e0c3c100401991222224266400b839a267c2b18011133a14b46a18c2b00122ebc4d18da9019e011c0058a1300ca01a400c81530b6e021438686cb173a14ec1f9826904c6057c0a88a11049207cc5298147005e01f44d08d9508521c3c0d3801f039a340c00a87fd035100be0048baf0022267400c85b7173a09a44d181cd133e002c509806500d2158c067870d0a76098c0a88a11049230ac0f98a53028e011c0428cb508c214b436583f302be08c435e81531326) (q (ReplayFast.packedGroup 6 0x265c00a8009175e2e6c1348637049230ac2e78291038e0764529814701ca1b942db84671a06166c6648a4b1a862c6c017857d002e169c02184ff006e205400e87750dea0a2400c401b8a3a0aec00d86f501ba00dc58d80168037365400381cd133e00444ce8003132e00540048baf173609a431b82491856173c14881c703b2294c0a380e50ac61b942db846713262194681859b1992350c5968b1b0bd215f400b85a7119e13fc00e82890ee6006649b8cb5011a072200bc1cd1a06004461580090006265c5cd82690c6e173c5d78291133a001c0e381d914a615f466488ff1a8636544c9808f002a002c1248147133e0394233859b1a3228741ac8107196a24dc05487ff129228cc6908017046a234c4cd8c01004e082c4fd8025025604ea00bcd95133a16dc0e488df00de033200ac011133a019437d81a2802707344cf856304c600446158009175e265c5cd82690c6e09242e78291133a071c0ec8a5304f2039437285b708ce340c2cd81390b0a032458d87dd05a2350c0c4882d005e346406a80551b5607d44d2400b933e158c008899d0a5a265c37285b7134206dc0358729021a23242c28aad0a760f6433681b3030a005a003c1cd0016001c4cd400b8022000c4c9808f05520a7402582c5039a267c03d899d08ce004c4d1837b02b6266a001c0031326023c154829d0ebe012c0e6899f00f6002c00a88df0e7a05fc00981271336163c057811a802b264c001808f05520a7402582c513460dec0ad899a80271d7c46f873d02fe07344cf82d11336060400989a1115a087a005c003039a266c003c993011e0aa414e804b06b20b144cf807b13ba060424f81610e32004c357811b13421b5c0b3814507e2019c45680bb01720dd4208840b0e52087c4d1826b02f1000e4cd8019000e237c221800b039a267c00189470592264c544824706b2165c4eb819d06960d1465a8563002226742968d4318560d74253807514be07145f480bd019605cc23080330896294c59680ef002a34bc03087dd11ee29643e687cf0f3e1f4409183ef00561e942328411078900560e6899f128e166c664868901b6340c00a80331b5634640088c2b00122ebc02a878b0472252453584a3173a04340e44019839a340c4cf899300062a240088c2b00122ebc3de80330522251c16483590016266c5f4844b14a6005458d8121196a0924230807506ba043c00388df1b56091c4eb8345067a34646a1859b01de29f41fb8239035201546c98a5900c228e401e848c800f264c0e6899f0006251c164824713ae02740048011133a01fc386800b000e08fc4cd84a700ea02c402f8198800f266c00581cd133e000c4a382c900fe02744c98a89048e0d644eb819d069632d40048011133a1c346a18c2b094e01d44048a5f01862fa405e80cb02fe1184019844b14a6001c600874f0d32305460b89d103de1aac02f802710cd001e0e68d03002a166c6648689133e1f7465a89471a3201543ff8dab146602b40204003932628740014005802230ac0048baf0341000e0e6899f00220014003800b185600245d78993011e000c087823f0066266c1ae8c01027e294c00c8d2d1a5e26ec18b8a3906360cfc014859b199200446158cb500122ebc3de80330492118434480db039a340c00a81af1a3236ac6a1899f13262fa43a786990ffe02a451989491a42128c0ab81c9004a1fb405f8a3b0352086410d82e91b2614841f08b9d06d205ac20d4019800a166c0088c2b196a00245d78003006609242308007039a04fc5298d03180206bc68c8dab1a862fa43a7869900a9000e0e68d03000a34644cf80030fba166c6648011185632d40048baf009e1184344891b1326350c0038dab163609940a483b114a600543c589490946055c3958d2117d229f404a4003807e00446158cb500122ebc3f280330492118414881cd000a26744c98d19000e36ac6a188651a06166c0508b1b173a0ba40ec8a53003600444ce80a1039a267c394800b1a86001c6d5800506b2264c0478019003e0da4214879f0a22000c2b1852d1a5a34bc4a089fd063600e401d83331456285c038885d099a1794254899b0136110c0bf401b8036015201fcd950016350c0038dab000a07344cf8011133a0d644c9808f0032007c1b484290b3633246158cb500122ebc019824908c21a243cf85110006012c68c8d03007e00245d78291089500fe529801501b624dc0e489490f1634b46978317128227f418d83b504de098412e8267091600fc0a780390b5216dc072839512f223140c5403f9326023c01d8333068a121a01dc5b3058e05ea01cc11106d210a44c9808f029e04742d4841b02fa1e4c21a843d035a030c4c782eb026500be0048baf002230ac59685e8803f00245d787e500660a444c98011133a219461589a11b26028458d8b9d05d20764529801b039a340c00a80090022166c6648c2b196a2ebc019824908c21a240018d1900aa05c40d4401b8fca2cb42f4401993261d7c02c819d0b66226c215801a800b001c6d5800b039a267c2b18d43132621942d388cf011e00641d0801f003207344cf8563119e0e844c98011133a023c2d380071b56002c29682230eba144c06387cb088600142cd8cc9002230ac65a8009175e092423086890522267458d85130eba088c4c981cd133e158c2968d4310ca340c3f284fb0e9a) (ReplayFast.packedGroup 5 0x7ea00dcc011336350c0f5807303da094c4a4832100361ae458d827e801b26644c9808f10921124596823b01b20ec45d7804f13360b1c16181b91856294c00b88ef06aa03bc14a89c9068a287465a81bb10ca30040c78d030592350c032806900ae26846c9800d001620fc0528b9d056a105c68c8151163606f452c8401029a065200ec1ed028100564cb807d0272061a007c00f052500364c98295139220c44248449143a023c1648355031e00542db89a1001a237c39488c90a0204f407c4015858e0074600899b0046173c5d781b918560a541588d03141e264c6a1806500d208d437a831f132a2cb401a808f143a23bc4e481bb01b208ec146834f196a03bc1a283b1026a018c5298b1b05b6053400a8995011e24a40dd8865063e00d459682951a0626645f48927001e17345cd87410802295c0f583ff03da125413f81251b5209c40948972803b008c2e78baf037230ac4c98b2d0476047c22c401b9b2a2684095814b01d2000200cc01d1302041a00bc2f9059a050c0a3401581d60072009c1e513020072004c78b1b2625241778da9134626846c985170361001e0088c2b08c204dc65a4003932a07344cf8011185600245d7899310ca000c4cb8b9b0b9e001c0098947021a2c6c59685e9002d004e0e6899f0006265c009853f0022267437285b7003215e41e988110e46001c00a80e50ac6119c4c9808f0036021c00f875f06b226aa00fc993011e00444ce800308ce07344cf89970dca16dc00c8579077e004c29f83d31022001c11983a10ac60e14398883108ee217c079829d0519006e6a18009002226740018467039a267c4cb86e50b6e00642bc83bf0fba001c0518dab18562ebc5cd82690c6e09242e78291038e076452982791a06166c4c98d19143a015406e4019801200444ce800308ce07344cf80130a7e0e8458d853b175e265c5cd82690c6e092461585cf0522071c0ec8a53028e264c4328d030b36332444b801900d6144c6ca8d43165a17a42be80170b4e1f2c00e88df126e07244a489f7146628744424019839a267c009853b112e00444ce80030a7e2c6c4cb80070dca16dc100801b0012004400180131636265c2e78b9b0b0a2fa40268019002d006e1e988110e5e02cc00d8be90031006e001801701b900660e68d03002230ac0048003132e2e6c13486370b9e2ebc148899d000e071c0ec8a53009a15f44cf80cf1b56119c29f83a1163609240a3899310ca169c39b801d08ee01445968d43119605dc0b14013839a267c003856304c6000c4cb80150022267407286e50b6e264c43280130036264c4328003000e004c6ca81cd133e00444ce856304c6))) (q (ReplayFast.packedGroup 4 0x1ca468c8023005200944df802f151200142e28019106232d40d581e1000d00064c9800d132a023c1b489a3071e267c00d80008013266c4c98075051a0072003cd4301b203fc0038927004e2e740228a5305b603ac2cc80130011003e4ca8000801b264c14a8995011e2664006800f0336267c00586d9087e00044d1400f933600344cc8015132a003c4c98995011e0e3a007c99f0016005c017800f1345005e4cd8993132a022c4d08017052a007c4d1843f00ea0454018801d8fd20074010403193360454146401b9326266414a8995011e267c00d8022801f264c4cc899f004626540478295003500364c9899b132a023c0cd899f0062003c0064001801e0002005c00f001500be00781828057003c2ad4029801e139a013c00f02c9009600782048047003c509401f801e0f7a00ec00f0149006e00780908033003c0404017801e01b200ac00f0a5900166008004801f264c4cc8931000500364cc89930ac614b43ab82c907be00064c9884908922ebc027899b058e0b0c0dc8c2b052a27241a28831143a32d4047834f037623bc4328c01031e340c16483551a86015c59680d904760ec4529801713322fa42b1800d01ae003c4cb8b9b01ba119c06885cf02d2053407a851f003200546ca801b126e1d041b48da90d362c6c0008401003a) (q (ReplayFast.packedGroup 1 0xdfc1c7899f001600bc0458008800b266c4c98001134212bc0088c2b002a00341ba8b2d01b22c6c0168287132a023c432838f133e340c005802b001e) (ReplayFast.packedGroup 0 0x4cc8003037226744cc899b132600044d0800d052a265404780051346))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000004080005000000004000800088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000004080005000000004000800088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000004080005000000004000800088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 107, 122, 156, 158, 175, 182, 205, 207, 218, 234] 0x4000400a000004080005000000004000800088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
