import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021f43a86d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c416)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd7da8248)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14620c11803)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf63ea)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120810)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14227c4e89b)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114621440)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1458da)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5602c)) (.fork (leaf 0x1021c434851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf8dea25a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c2c857)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134838)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12681c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x144e82286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e003fe)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd0d9a244)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1376674cc)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb0d5a2b2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe95cb252)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023f4768bd)) (.fork (leaf 0xde19c2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf4de2258)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x14622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdbdb024a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x14167b284)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x101dfc260)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x121892)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1722dc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762726c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe65c5388)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1468dc)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61cc29833) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf03de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12d653278)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b434)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1448d8)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15a29416825)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x107607262)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd45a1246)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13a66d4d8)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xed5d3254)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x157ea8290)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc758bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xda19426845)) (.fork (leaf 0x1021fc3785f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ae0e41a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13f677282)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39857) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcad8e240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13365f4bc)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x115623444)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x128820)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14ce92522)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619430)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdfdb824c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1021e42c839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04262)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd259d338)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1386694d0)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x138840)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeb5cf252)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1488e0)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5)) (.fork (leaf 0x1021c43786d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12d8aa)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbfd782ee)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13b846)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb215c2a853)) (.fork (leaf 0x18628c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10de14266)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb224a)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a2540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x151872))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe3fa)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xced96242)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13666527e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x118e2a26c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe7dc8250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x150e9a28c)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1d439865) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f65727a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e895)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14968b288)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd5da4346)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1398c2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeedd63aa)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d418)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd8daa248)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x10c175) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f73ec)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x114e22442)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe45c124e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c69128a)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x5a034)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e82c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd219c32863)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10fe18268)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b724c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x145683504)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1021e43a839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1318b2)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x137e684ce)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea5cd252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1546a128e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf5de4258)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x126e46274)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14624c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10d613266)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdc5b124a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c4f6)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd3f8)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcdd94242)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x117e2826c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c7250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14fe9828c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf225c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d84a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c5788f)) (leaf 0x13a2344580d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c436)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12781e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148e8a288)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee19c1b827)) (.fork (leaf 0xf61cc3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x132834)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13ae6e4da)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11fe38270)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee5d5254)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x159eac292)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 6] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10ea1b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xde19c27847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1338b6)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12589a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x142854)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21dc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac578ab)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe5dc4250)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x1e61dc39833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc4087f)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a432)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x146685508)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106605262)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x123816)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1408d0)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x11a804)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11de34270)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x156ea6290)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7)) (.fork (leaf 0x1021c437851) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf7de825a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128649276)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe16c2b853)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x122814)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x136e664ca)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x129822)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11620c05803)) (.fork (leaf 0xf21d432855) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfe5f525e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xc7d8830e)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13065927a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2dc4f897)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x149e8c288)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10960b414)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x124818)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12b8a6)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14a864)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xe21bc3382f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf15db256)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1021f43a83d) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10a60d264)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd85a9248)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18620c21803)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xff5f725e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x120890)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec4f89b)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e2226a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5702e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf95eb25a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x20238440861)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1348b8)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdedb624c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x131832)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd159b244)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x137e6827e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b62f26e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf55e3258)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126645488)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x18622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdbdb035e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x141e7c284)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda1341680d)) (.fork (leaf 0xee1cc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1025fd260)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xcd593242)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134e6227c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11762744c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe6dc6250)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14f69728c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 33 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12de54278)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f88f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x111e1c268)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe0dba372)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x148689288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde19c17827)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10760740c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd4da2246)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ae6e280)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb5563234)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeddd4254)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x149862)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de1bc35867) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xea1942a845)) (.fork (leaf 0x1021fc3783f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x133836)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12581a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13f6774ec)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0xf21dc39837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcb58f240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x133e6027c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13683c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1288a0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14d69328a)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x6d05a)) (.fork (leaf 0x1e61d439833) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12be50278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f44087d)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110e1a268)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb836e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x146685286)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153876))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04406)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x140850)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb355f2bc)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1388c0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12a824)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1566a5290)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x85)) (.fork (leaf 0x1021c437869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf75e725a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13b8c6)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14426)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdcdb2362)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbe15c0f817)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff260)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xcf597242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728e3)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13783e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe7dc838e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14785e)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xea1cc32855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f8ae)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc758730c)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12fe5827a)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a895)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15587a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10960b264)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd65a5348)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15b6af292)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39867) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13365f27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3945a8a5)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11562326a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe45c1380)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14ce9228a)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5b036)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110619268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b736c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x145e84286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1021e434859) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105603262)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd1d9c336)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13866927e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11c63126e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeadce252)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x148860)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10a16f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12d82a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x126e4648a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x18624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d613424)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xba1540e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x102dfe260)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xce595242)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11862926c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe75c738c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf23e2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13d8ca)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a512)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd5da4246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b66f280)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x139842)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d53a8)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c2b847)) (.fork (leaf 0x12622c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10c611266)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdb5af24a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0xf21dc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1308b0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x121812)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63ac5d8ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe65c5250)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14685c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x73066)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12ce52278)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2b44e88d)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11161b268)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x144858)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda19416825)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x123896)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a66d280)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xecdd2254)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1576a7290)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x87)) (.fork (leaf 0x1021c437831) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf85e925a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc157b2f4)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x128e4a276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdd5b3364)) (leaf 0x1171a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1438d6)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x103e00260)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x122894)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc758e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a62d26e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1298a2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d432855) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfedf625e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xc8589310)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130e5a27a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4f897)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11462126a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c516)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021f43d875) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x109e0c264)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124898)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141852)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf05d9256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14a8e4)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 25 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1906131825d08cd18fe4168397073e03641e3847e8c2f1024205860c8c1716a43064603861e0c2c23f45f78d5e1ad441d45e58fc21f9416f45e386da10ca2e3c7410b8d174e41583450662172616882d308cd171e3a284808b8b033c068847e859b0b3c16684668b87209c0d88875035910964148725084a1ca22e0c2c3057e119a285c82b04d2142a2dfc29f054a11fa2decc951949136e26d8b028b77136c58045b989b62bfa2dac4db15f9127624e8a148b67127450945b1893a28422d7c49d141d16b624e8a0c8947128c503459d894628122cdc4a3140516662518a008b0f128c4ff44a7894e27a22c2c4a713cd157e25389e48ab7129c4f14559894e27822abc00b13b1154626789868a9f133c4c2453b899e260a296c4cf1301146610d8964895712ac4aa45178956254a256c4ad128d13462568944894324dc26884a11251145626889248a27207c2d945119036166202ac81d00a90d1e1a3882a846f08dc36f882c8a1f1f8427886688a1b1c74415835b065d142e19f83308a13185c45a86148a0f0b2423345038b4a1852279c61b0b1a181204cc09908cd137658c86e91635136e57b800115f1135e4f5859513d913563b8877308d101661418059051513364ae895f095313cc412408d8a0e023441344a793ba12244ef44a393f627f4083c5ad0b5e209c083882e893f27ac43889ec8253285c50c81291042174a24eca09091e282a24cc9cb139221ac4d040cb819626d2005c00b138a26d424d800b094a133c4e2849912ee261c4cc800b099e086c4e28499138e26b44d789a1132a261426a89748937262c433898c893326d44b6885d12dd002e26b849d099e2624252897b099a25ac255895b0952126c24f84a3094e12640058ca3194223aa005c00b11f1126624c8906894f129c48844a38946247a24fc49f125d126e24d893e895312a44a6449d899e129410d84ab095a26744cf898d130e25dc4bc896f12ce25544a384db0942127449389291246245c10e891489b724dc2ad893289af133c252821b136226cc4d084d31332261c4bc84d592ca257442c895e89a726844c5886313191346268891309062452268c49d122d133e4be848b12fd129610d84cd12d1086e26784d1094a128424e8939127624cc49389291246245c10d891489a312b44a444cf8956255a266c4cd095a12a44a544cd89562562256c9410006250a255c94f090e2542254c49b094a24f224dc49f093624b224fc4a3093e2472251c4a70946243a253c4a70952328464f88e88953002c47b44a789322412252c49b094224aa24dc49f0936246a24fc4a3093e2432251c4a3094a327c64e88e6894b002c47a44a38932240a250c49b093a246224dc49f0936242a24fc49f0942327464d88e48943002c479449f8932240224ec49b1212127424f8c99192e238224fc00b11dd127624c88fc8937126c24e8c9b1932238a24ec00b11e1126e47f8499903a23ea005c81911d9002600488ad0015125e00488ab0015125600488a90015124e00488a70015124600488a30015001e004888700150016002884b000d123e0028849000d122e0028847000d000e0028845000d000600088430005122600088410005121e000883f0005120e000883d0005120640f881b106d11fe40e8819106911a640d881f1065119e40c881d10611196408800a88c7200400544618f82002a228c7650015109e37a8006884b1bcc00344218de2001a20fc6ef000d1076376800688371bac00344198dae000a1ebc6d500050f4e369800287a3172400343918b8e001a1c1c5c5000d0df62e1800686d3170400343678b7e001a1b2c5bd000d0d262dd800685f3161c00142f78b0a000a179c519000d0bbe28b8006851f1454003426f8a26001a12cc511000d095e287800684ab143400342538a16001a128c509000d093e26e8002849b136c001424b89ae001a124c4d5000d088e26980068443133c003421f899a001a10ec4a90005086e25380028433001c2528004842f001c2518004842b001c250800483bf001c24f800483bb001c24e800483b7001c24d800483af000c24c800083ab000c24b8000839f000c24a80008397000c2498000830f000c2488000830b000c24780008307122c0044181891200220bfc487001105f6240800882df11fc004416d88d200220b5c467001105a6232800882cf118c004416588c2002209ac421001104b620f80088243107400441178836002208ac4190011044e1b4800882230d9c004410f86ca0022086c2590009042e12a8004821309440024105849a0012081c223000103ce110800881db087c00440e18432002206fc2150011037608b800481b7045400240d98222001206bc10f0009027e0868004813b042c002409b8212001204cc0e10001025e06d8000812b0364000409381ae0002048c09f0009023e04e800480db026c002406b81320012034c0970009019e04a800480cb024c002406381220012030c08f0009017e034800080bb0194002405b80c6001202cc061000900ae02f800480530174002402780b20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1c9c41448c380020892394c7291051136600184d8872f0e5c41648a78912038a16ec2dd10510b86170882885cf0b9c41442e585ca20a22e5c48f0b952146243806e8d0b120c016425b800a096a302c39f10590e561ca882c87370e6c4164399873220b21dcc3b9105d0f061e0882e877f0efc41745ff891e0462211c4930845052e0a58820828b05144104141828220820a3c147104105260a48820835706ac41341ad835a209a0d4c1a9104d06be0d788268abf1814410453b8bfe2082256c65f10491236004848c8937209c34986848153157c05489d3139215fc4e540a9914e14ec4da849b0a7626d445380a9095a269c4c7852d1096133428b84d110ce145449088511245126e4d089a5093612b2054c98b015226323a4cbaf0e922ec245ac82509e21f842ca865e8287050c41048ad905e116c4178101094902de05d80b708cd22ae5268623149d140e30d850290cf219c49a453b8a7626f236bc6d718d122a636b8c66914f14ec4df44cd899a2582425c84b12e1228e413808b0422069a44dc82509de224e41286950cc51af63cf87a30d79222e5b582a716d9221e5508699154521d65d78747176104261418109050921c63178193090221b6002847e90d72b741058ada8f772abc5588aa115462a544428a8c8edb1d3441d440b8f76102c41746cb846620a22ecc82708b602140d345d59052180c41482b7067e0b9a2d5c7dd0fb620ea2c5c2b70669155e41687e10fca20a41198396865f0cd4449832e8a9f1d0c39f883a8a9b20b411783c7073514be413808b0a33116c0d344d38baa1764234420b84161b2c41344cf83e6078a257c1a50346119a253c5ab0c190c8e191874710510eee1dd882e894b10443b644a3890612ba24fc5df0bb611a224ec8250cce231c331421b904a1f7c2c5865e81970c3418488388017127c435849d094612ac4fc84a70a9e1464005821b094a133c4ec89c913b6262c26980cb131a272c297895e819725944bc80cb131a272c2a6896e8197261c4ba8985133626b406589c08a3314644ca8557093226a22a7c5570932153c4d689c30016276a435c1291445127e51b8a3510d6289424f8a2690d712ac4fa859d0b6616160948a2089571614435853b138612ac2a789ae90d7275c29d89bd136a27544e5886d139114ee25589ab1352134c256c4a1132112ae2508519132d128629d886b10e212ac2568867094121c6266896290d7212c4b948679262132c499486595d2001c5754863964e0014594485d966a2cdc136882a90b32f6c3b18bdc8f4f217442c882d18761e9c61e485d904230ec1fe8c3c90b330ec1fc8c3c8daf1b5c63287e718c51b5e36b882c90ab321424b8c868aa332340048c8e8a9f14644cd8551109612944bb45198a9e2154266851890ab212c4ba44dd9636137441782471631069e0d38826909f20943ef884d8b26197a425c96d011a25ba424cb6516ee2de45b58b6d16be225c5ab48478902122c23f45a58b4a184a422c00104ca08a411248438cca20923e7c7cf0f3921063fe86fa907f147c25984ae907b1c6c27384de906f1f8c41ac51d0a3e11a2419c82709f215ac1478688906320a4276851f0e4e208e1e984688c171edc30588310dce208a418c7a50dfd208e30584688df71bec198481f89da121c38d84f70dbd207641287e10cc10f3660e83cd183d1cae20f841b0e550d264128367069219821bec825049612041be83910cc1206e308836504961202395c8290e46236439542ef84ae0bbc2b547238e4620a232ec65d104920560ca883886cb18341b2861090270ad4155847e90231b242d3860c901f1b2430686c70b4613e42404801975e2ec418887511051144e3068611020e0d9428947ff83260502283c2c50a0d06c60d88826820b0bec08283008edb09141db476b8ed61db423446018c0220823fec34510551fae1a4837d0c1d1f9e3f588248fc715b412987cd8af21202199c82b017a11e419947c1868a0d1c2a447b381fe069a3d2c6f70df211a23cac3c7079211fa3c9c8290e52235439542538ada094c2b447258e4a20a21b9c43b06e610ca3c8c74f0f0f1d4c240478581de19423c1c82d079203bc1cd439d905a0f24077839c8f0317d40a3887902811dfe417823d078e1df61e0887307751d9e41380f9037a06a23b2c23d06360bf23abcaa103862a8a22fcc6b08be31b236bcc6318ca1b5c3f188288eab31ac22e8c6c8e97185445886128e931d2c3a484808e5b294c534471f8ec220ea38ec8b30ae51c5e39688288d7b1fc435e4707989e124c62846fd9102078a37ac2050d690c465d7831117611bce415833311360cba378cb89173512465f3849117d11bb663786ec8ddf20ac163832e8d1b1a3441346d58daa31e2376c6d518ed0b8e17188288d9f1b2436286cf0d6a209a375c56f116215c2374c76309921b1a36fc51d09bd0cc6198882a85c70b8c44582e48dbb237c3ce46d9983a0f2c60f46d798c6110463246d598e6125463a46af8e421aba369c807102d1b1e2b488c10ad51af63fa883a8c9b193c32684688d6f227419846b583360782357c71f08d11a16413868d11a61a12341c28f0706120232dc60d1196183a32cc32f105515062a188c10a81195e374882e8ca70ccc41546518736222c1ce41b9954206e455143bd877a223c1df446b892a11aa324c20d03d5)) (q (ReplayFast.packedGroup 6 0x258634a848092ab2554417489590560cd444a833092bf29fc54a495d89821edc381495b897e15a24acc6950d11255e2c684ac92ab0f0c20183be90f3078443c81e692a7209c2d189518d261a2a4a7c573117e15b24a6c4f10d66150a4a5c5d10bc2133c410494983e207fc0f345cd8d5a1732451c82708b6040445147ed8fda11044144947895a09bc42140b18e221c3c41d40ad815a02c42334235846e08d4414494587da00f414141ed833607b24a1c6a90b9b1734353414b90420514437814a9283208408489270289102e20584070dfd1eb609b81390a0d18863d686210c2124fe37f8703083a206a444c37106de119a142c28511120a2249ec4ed0aee151a49dc5910cc1175e2eb86a6927320a4277866305e61ca227bc44108761f5a0f6c0b303d9137e27b84de90bf20a44168233072e181406c85d48363209c0d7885f036124de11388c2926b00c4058811f0d0924ce12188c2926303bc0a4492f806a248a496c22b118524ae0b981770c0503ee07d88a692530e041bf846690ef050443b8142924f05cc0bb847e924b02f41ad833a924708cc1fb82828fcf10ec21941ed840a07cc08e81ec8efb1df441744418fce11044164921904200ec0bb814684f309dc13c8466923f2ee45dd8311174624765c68b92923720bc1e2844d07812466417845b01fe0eda2ddcc210b75245e6008c108b632fd45e985b0922b2ecc5e148e397222e92438cb91174121965b78b8290c72d1c5ad4599968e2d8228bc5170b3121765538aba90ab2a9c560484b8c822a42423ca7b152120c653d8a968b5b16b4534412982522912406ca2b14891e9e0948a3e8e0f28ac51f46df8da2219455446d18c82218c54946418c82217453e46418b5a215453543d7842e085417787e30a3a20dc1eb88308b5b161c2d68a548b0f04a42c38a40825315640948a2c805b003c0068483009e1904016406f890e02ac03a819900dd1a8615a870d0e260aac423459f8c52062c43845018e42139424386470a021b7a1b1c6d10b3d084e40686a080f7084c03d405786c6015a250c4a111c5134625089b909a2212c4e84559894215643d389ba8daf1c1c36b486b90d61b5a46ec70711b9244e43588dc92233064615490f983630a2486cc191851242e5fd8c0a92132fec6044907979616e2482cbad177d240e5d58bbe92032eb45de48ff97562ef247ecb89173923ee5c58b9a91f32d9c5bd48f796d22dea47acb6916f923ce26e8b5289b72b1c26d48f19592136a477ca9f156523b654e8ab291d72a7c55a48e994e22a1a473ca731511002e0058a6091cb002c52f48e393721562250c8e30942264a471c98f134d154663e85508b6731ec2a8459d98fa32022c2cc7b190102a60548a488a2b02a4523400b8152002c52544ab8a2a28ba054c8e30b0a16cc2ce80a9095627da471c5151465238628a8a308aa331fc2a846d598e21b5236bcc610dad237662f86d69153317445448d998b622a2383cc390e0d21ae61b8706907f30d441f4867986620fa2ddcc310b75216661785ba8b732f642dc45b597ae16d2248cbd5092221645f0449189222fb226ecb1509b916be58885ae8b372c3c2cd45999616166226dcad909b5156e56b855a8a5b2b54296451795a2145a432ca8f10c729e442eca6710ab29442d6ca3d0b0f04a45144559939e1342094c84b025216b42c389ef139a1562094c1291435212e4db87a7931e268a266c923099916f649084cc8aa316f42a88855191515462a88c928b7b16f43d3885519111e9e2a88c908e0f1c1c62687a718851c1e3838c56907f20fc62587a7188120fe3838c548b7716ec62487a7187d16ee3838c528b7316e442c8be48b7312445f845b58b6a21645f145b589222fba2d8c5b110b22f7a2d8c49117d513762d885b509ba2c922dac863166516c642e8b408b5f16bc2d884dd164516c64318b308b5f217459f459b8b3616bc26e8b208b5f218c597459b90ba2cf22ccc5990b36137458f459b90c62cb22ccc85d1675136e26d859910d62b9a2ccc86515e9156e2dd855b10d62b922adc86515e514b62dc852d10d62b8a296c86515e1145e2da851710d62b8228bc86515dd145628a85b1015227cc2cd45158252287a268c4d10b5e16642ad89f089a304a450e44cd8a5a212c266851709a2145443345978b2e2092400cbd1068e2f3a3b6c4d30f4a11a4262883e89c72ebc5d888010ed9137e24384e309bd169630d85a491ab20ac165835b065d1f96415833f0b150e7e3ef882d0fca1f84365839e81c712241b880e901c5155e3ef8556907b121c41e48cb890e147441e48bb890620fa3ffc82100761ffa3c2c487011201ba112c82d07921e12000c00104520dbc112487b890e01d415e806e8da7122409580fd01c5002600486d290b71d8c3774817890e1b7a279c4f310411ef64e5857f1391199e180888f06051996035806105fd1516182885b05fd125e2a288b90a9512160f1887b03cd11be4128667117619921f5c343092e0fac23784848233123c1e480f702e603bc08c47618d9a00243de8761102d1946328882c8143122c05043b7876e20ba345c68b104d1a1e34388268cc7198c41246618cc22092401c66710491a2634488268c0f181c41042df85be20a224ac4951005231e24b848486730ce44154337866e20aa19ac3351055146e245851a8e4f) (q (ReplayFast.packedGroup 6 0x2cc4cd8895066a1d8c413815d000e20940f881f7137a20ac059899b066a0d4c1ac80c50f5e20bc4b1815b051e1fb43f082e7046620a2147c007105602cc4cd8335018a26f43d7882f08260d4c1ac81f103ee258c06a8331133e25f41df877d01fa0bd41358467018e21420aec94b0f6e0d6c1a9835902b9095612a828f0ad503ce417845b01e509ee3f0866284a3186c24041358c3a1842062c82b0166266c19a8359000e20940f881f7137a09443f687e1105208cc2f282e7018a032c1f7839f026a0a02128c007105602cc4cd8335112a26f41ac83530ede07c40fb8763105e267c12886ff0991056e17682eb0ef9035641580b313360cc412c882b0166266c19a835b06b20d4c00381f3104207c40fb89bd112a1d8c413827b0f6e20ac059899b066a0d64003882503e207dc4de833102b6035213dc7b70ba2057212cc26b04ca2652128c9b7105d057626486ff127e129c3068833105e041c22e80f282b71f8441487ed04d60994119899305ce0fbc06540d5800e20ac059899b066a209c1ac835303e207dc4de88950ec625c44c189990dfe1322003c9bd105602cc4cd8895066a1d8c1988007090a078c1f1894b0f6e1b741fc84c90e0624fc30880d50ed217bc2f5894702b61f84412415b90521104119885f007203da06ac82b0166266c19a8763000e079c44a848512960cc40f187b701aa081c264893f01da094c17780251042048c13284670f0a01d441288290fc214d439440f7856a0a02079c247134d03b612c82510ad503563db8763104e0d6c4c08221099226ec49f4007905602cc4cd8331000e22040f2802504ca2652003c9bd105602cc4cd8331000e1edc135826504d220943f088290466264c1fb83f9104217443e140d39826308a01fc82f01ee0f241de4007904e20ac059899b066a0d6c4de88950ec60cc43658a8b104e20ac059899b066a0d6c4da835906a62b2c4de889516ae1d8c1988bcf007e262c5f98a6517822e0455b897512e209ac132826918b2260c616882514ea1fe43fa87f70fe2221c5cf882f12ce117407983f90f12001c4b880f30f12260c41387f7105e117441580b31336209419a88950ec6057426481e50dfe05640ad89b2800f2d0c25087a109ae1e8c5ff849911c202a400588e911da136c479800712ea09ec01e8b6b144a23e44068a5d14de2a0c54c8aaf1586156c2d78b4f16c62ddc5c388fd0eaa2e145b98b5f1696166c2968abf15562a5453f85ff14d9001e00387f7105e1174250877f137e0804069899103c9001e41489b1046603b4140843d000e080405881e50e1204ac12384670efa017c3ca80d5019110f611987f7105e0d641a9876312c62664302843d06ae0d4c38482b310711b2e3db898109921bfc20e897104d2260c36585d10dba206c4e286108d971edc26486cb0b460d9430785e10ba218a4410803d02951b2e36585e1103608844dd46cb90420fdc01e814b0286027c07886a112b61b2c14049c58bde17ac4a345ff94ae22aa250c821094200f44c7811d09a3054c0a540f392e2260c41580b313360cc41348335112a1edc41387f7105e11743b186dd0266079426840ed87e62702069c82501921acc45a80d501a603b4079847f0f2a03dc2ff44a1904200f44c7811d040212824e1c8250d2a13bc46249bf8fee20bc22e88250ec613c446286950d3219cc4df848113860fbc1f98963107226643be870905d6109c210846b087a1c9a4e1c9c30e12266420f841b13821c9a4e1c42708421c343938233050126460958990938310fc46349bf897e1b1a4dbc24712c61df24a9cb9317462ed2462c8250cc2231433144d1936e20ba250c821105e052c0a883bf12c60fd40a1838d118d1266250849909a10576413882b0166266c19a88950ec6254c3db84c902c205743fb86ff105e091c22e83b6937b1da441649bb842e203a4dcc7df1049256e41284f1103a12b434a8673090214cc4ad49b7899205840ae89b30dfd00fe2de803f099925de5a58b5e8c6729343198a4e8eab20bc3aa8b99174e25da287c58d0d66143a4d9c247076d26c64148077061e0b8a0bdca4d02f6293a4d7cbaf06422ec24d6c82108fe249c01b814a93571da441648a188b6091417d88a1060d223641783bb111a0efa4d4cc031825269e4b183ba934b16142d949a3949a18bc527499f88ba114c4c1499d94ee29fa30ac8270b4618541c8868c8937126c41347c38f861e724cdc345105526663fb882f12c6091c22e877c8f232ebc3c88bb085e7095c128872884df0bcc137872892ef241448f890712ed126e2d1849a932f20bc22683c5077525de4848bc7130e25dc6024995832e06642334203840607924c9c5570fc21fb404a82df1323017c23340818102028246bc70311ae1c124c7c1f3023a07924c4ca4d0c52293a4c3c82f181e1b644868c15184a25924b1c3c512c52616550869b1545260e46f87d692d7241448f8907178e24242da896a92fb25f441749818ec61324381497f85de1ca24bec2430ef925ee5d38bb892f301c4428422183be076c110881a92ef16d45fc4975960a08d458349738262078249ac051126925c641580b3068a0cc41358265095d25be10386b492db045c41c496b921a2fe44b28969980a30546124323864611fa4b3cc450826311a4b2c91310ce1b5446c85850dda16ca4b1c3c31071) (ReplayFast.packedGroup 6 0x20b41f883c30c09285e38a87e1142b18ec4194a138182119a508c4b90505283e05980c8896b271c25a8282938f130c4e34a0d941a187240bc4e7102d283637287889417187c3094a09840e170a1bbc20b10f105760cd815c86eb0dd41bb846691a3209446884ac940f02fc42840b5816a02e423348e191c2275a502cb431695280e4328a01855e0acc41c49ff8b0e16b4396817b1471274e5da849193a62f142484915912e2dca128c61f04a10ace5b582b316d90abe5b682af16d5225e5b5889716d916c648a85b08d130cfc41446878d12232434347ed8fda20924fec82f079203e444649fb8246049423348d191a219724fcc10b08fd27de4138a8b110e27d654a8aaa92d3149c4b447bb82ee0532004c6cd001117163ab81b9107102062e2808088af209434988c486e72ac43dd8a8b15290aee15d845706e521860f4886103c1173e26385cf0966128a1e7c3cf107127ce2e788ba8f67209c22d87b293e32a844dd8aa28b2b20840f9814488d70c7c23540f181e2165441049ef810e21424dcc7e1137127b65dc8c25178e30544ea89eb8a4e301242bc0ff11190b8641482e710ae0b82118c23108fd26e641489eb046626e441649eb90520d2c17349e981160c024f3c00313cb0c6c23f49e38fc212b24f0c0030901036606c83ba86cf0d9c3094191831a0644065468b84161a2a075c82501d603a425687df1059165e410814701e303c42cb882c8c7b2d5c5ba8b4310c5067631e819d104d04d635f813493bf2934527818b032611fa1b0c36113bb022c17d47cd8aee1f324edc2331059276611983e70505027e0a1809f028922f62b688bd0ae1261e116828a92cb03d445349518572090c49b4593821a11fa29dc8210b261e8429d49438d8a250a405cc0f121a244c36a8965182a309443388d90dda202c4a34909806a04940a142dd90520b7444c82de920f123c240480190521f8411b45bd90521c5c39345b58b7a20044a88b6511ea1bc447f89071212261c6028bf90b6a2f1c5dc8ba7172e21245c3427b8b7a20044a88b79170e2dcc13d41f98b7a20044a881f892cb16f44c348f38b7a2592435c5bd10d5238640089068b63254440085b08b7716f42dd48598b7a2162248c8010921135e26b88e08a2f25d428b459b92ea166a2d7c9750b5d14564ba88f2899b135c28a44ab89ae12aa094c4cd09ae04a2054c4d70151212e26b84cd10951b4626b84cd0da11e9e26684d70f4d1b7e26684d70dbe2aea2d6c4d7099a16b22c3c4d7099a161a2acc4d7099a156224cc4d7099a1262320c4d7099a190454b48e9801623a2473c00b11cd244e2de89128daf16f436b48dd8b7a237241fc5bd107d219e2de88669217254448549d792a224224eac8010b6916e64008bcd0b71274e4a88bf68a4f25445fc45258a4a149c26a49d181fe229a1ecc3d907f21b724e7c4670a0e090c17d46578d56195a4e6c143005605224e5c12b025e119a4e4c1e910d207aa4e3c51f0bbe128a09cc1370272119a4e2c82107ee050c01e80410a8126ce25984b510420fa44d949bf8f7629d453f49bd83be12f43f149bb8d3a1a6c24049b786ae19624d9c1270285195e36285dd0d4d091e1238656934f1c6438d8468933720a415b860305c526665b586a116d9264e01982848f7313243dc86fe93230c5418e8838931b099413584668b1720ac1a0858a9317048c267497f90520d04171432f865e20aa2bfc9cb0afe27224bec98b0a4626324a9c829171e0c444a94979905611e42854973899a135c2c3872d115525ae15082a31071259e01e83f70299256e31d8643104e067410281ea92b31b5446c86ed128d18f631e8824927720ac13488e5868a1ade35b86528017135c47289591472255c49d800a92b31454005495782f628924a8c77517e5135e4f5895113d627b44ab84d71049255e078882092a320b42cb89ec8b7b311c3db44cd92a2133425c85bc92a320842de80410999251e6418550927712ac054420d814a08344c74931824e22de20383e4912b22ac5134031824a00c2023c047005e1a12252c4a5105d21ee0b989308617023428282fe849b08f41858544843b093410e8468844709141ab8304806300c4342421f843e088c2b548338ff2260a3e1c82709f225622bec57b0afa20ea3d7c57709f215ca11bc829046e13c4392471791721c5a2c8c42708421c9a2c0c581116e164225fc481097e1f8a3c4c7b70992127c49f456f8aee13e42b74045805e0114342475988120f923aac4ff102d1b2e1ab87b71301164641286931275160641286930b22210a115c22b0b0118763db84c90dfd17fe09288208bcb1aec35981e5023a20821c1c4ad0706198a2c1c8250d66255a2c0c24111850d361a687591051142601a868486932094413834912a113d628286c689430224037444186ce183a21ec07f12f1104e34c88c487c710d4219439f8b06160441d42ed81da25fa147c61b0b46142213dcb8503f32e645d3896a82bb115421940d580fa25e2062c20512e5001e41580b313360cd419888950ec626f400381f903e607dc0f8882101aa03141ad815d06b20d4c059820503c204ac012876f104a20bc22d810112c60eec4be82f508ce21ec42881a7036620a427a888504f505764a587b7099224fc30880ed04aa198c40185eb04d21f0a062c0d5000e07c40fb89bd1056)))) (q (q (ReplayFast.packedGroup 6 0x2b6c1434a558eba131437f449d893a2952021c0430d092586349896095ff00d40164afd869a0a0a52ac66308de1fb452a4afb806a013257cc0f109592bde3ae861c95eb0d6c377496d873625b4579c39702ca0e6a4a2c3451289256622e88dd12b12bc63ba876f0eb220ba577c4c904a624fa576c4c90f6e184242ac8550a592bae410803d104203a4086c3f70285023e08680dd08fd016e047805b13f12ba62df828495cf209c08081b081cb03d407288a68ff70fdc140445f912e2d5a22ec45f08ba20bc63587fb18d9117e22f882688bb31ac22e8c6c91cf298c53788e686e72a6c1b94ae58d3207044134683895a1a0c3314a6581d203ea531ca63033a29924dfc827151a2a644df4ae3905602cc1a28330830f061c2638ad085230a441454ae193d6305256fc85d0a2d2b7625c8041104101be04482bd00dd2b6e02085428b6321c42d84ad9954206f4551495b816604740f9895a95af070453a8aa314fe27d256ac207017a21e2569c92701de051a568c7a511ad1a2626987150d120cda567c97d136a15fc2c3455992fa1562566ca81152a2972385c4c90eba1c2a523c08b148d2b2e4de8b629593029c19a4ac788ce2b0604482fa8ab315fc2ac4a6b890e11a2494c93906ae29aa369c82b067221a419b402992521b4a013c029004e0a1a4ebc33d13ad280e0418a0295771f8431d899e920f0c6c3a7890693bb116c4ee42318462180c55d847e86c3091422d8360957b0c3c041866695771e5412d4ab981e2200a55acb6b10262db2559cb7710922dac5b68a5f16961c344f88ab18a5a2aac55f4aa996d62a9e1e78b6c94070c84333494794822dd45c28b93123e2e8c50d89eb182a309443386d70daa251c37688a910b2308c6098c0309222ed45db8baf10e20c7c501442f886210bc0f1489985f6226417e4aa592a61242126c603049a0c04041847e852b0a5c14a828691d716644754a9f83de052a1cac82d01de0f241ca4a9d931a24ba54bc33f124528ae4498a2a952703a41cb42e785be01ac1734a91905213c4547490b81fe038a296c90b0a59145e48585168ab7242c2ad48f1921623c226dc90b09b52a3e41487e10e492a1e364882694fb20a423f8603045a0b9253dc4c90f6e1874385825f054e0a2a3d9c7b3032e209a483c90708fd26ee53d89bb0d2606c253dc48113761a540d845fd904a13c42fe4a7990560b0419f86fa817708140f0404d817601343424a73860a019c17d42798a0e119c13c893294d70cfc15b833a92d30674321863b018a209a47dcb4b16ca212447a8b8711f62e5c47f8ba711c22ee44868a1b12d223ca2c4c5890b2d075e29086ab0d4d073e0eb81cf0992284a534c875173d26765578373110e2672345c1e50dfa1a2a505c4c11415299e4dd88248c6b293431a8a4e94c31324362836494bf2dac3898b6c94bb2ab453a884694b730341d58c0e94ab0e5c078c0f11049294e41284e90c8e12b2528c4c10c3e18420d6c6431285026e4138207035a026c0d34a4b813a0f02524c6bb0959291e10381a6826704cc37a40d9905e03e406c48af8c8a191c23445cb8b1a1a4c30d85ca87fb0fe41fe882d0f4220822a4c549115e24f2522c08b06b60bea485cacd0d762b2a054c90b015221fc52140a98152296a43fca4d149e21fc51c4a419702134c5bf4a3f8ed220b2295c24704821bfa294c5290a5611a251ec17902ea20e251dc8250fc218ec46248a5905e12942088245114a0ee250ec33f046601622fec8250fc21acc3228a1c8bf717ec2fe84ac86eb12bc1ba88a68cab2abc55188870caa209c5328a6d137d28de6128ba7182a2ee450d89ea946b20ac15b835711dd28ce513880d1042295c52c817b14721c1a518c0b303e61bf2517c20b0992184237ec6fd03c928b61a3872891df20ac12f88ee94570e0c2404a13893e1832253c4c9094d175e40486c30a42175a2c7cbb5176e21d45cf88708abf208430d858f0abd27ce02084a289a70b2c41541cb8396134a2e7c7a50b9d275e1a1883891df0cfc19c44a78d92129a45dc0b31275152627685770a9113d63ae84f489a7134c45d48eb96e6222c31e488591de23ac5508aa315322a344428a8a92eb14a429584d48b7326d44be8498858b20ac16289b6805720b41cd8149028600ac3ca45278b72149a2cdc5b913ad14b6296859a899b133452d490b81522972293c527121516be2938c0689bb16bc4ba84dd16a927562d78b50937b16bc5a749b99792275249cc0bf142518ae18888290f2218b431584e28d771aec41241d583aa1daa040c0210101195e29086568f6b24e44124271904e116c04285c301220bfa115c271057e08aa004c7b5001126063f689b890f721ec410497183ba26f24a8c82b06ae097c19b45818b0220922f2c6ab0bc917fe35586bb0d6617fc0f2494b86ae2602441c88312e124b62ee894a83db11dc0f6444386de090c496437b8fda110a133c26706f62542422c4c313e50f3e38688130e26241a1e6cc1d183e0f341e74031815e00c238bc199017e0b243c24421884220a421387170b2120661b782c50486211203cc4a9103201e2406c4d7101928265048826945302f419a43ef87e60fbc41c4a23824220e2510c1f51071287e0608330943b1624256484f904a13c4359884e94372f1c4ea4a1989921832028c0510d090fee1fd88c687e3) (q (ReplayFast.packedGroup 6 0x5540a3449d8ec60d6c1b343918f4e0e42231c4c70945111e26382c488830d3432940eb8d7603aa1f0cae508fd0f4e4d7847f07432ebc18d8bb087231cb444a897c86cf15bc25f4333975e2ec44d789e70f210c9e273875485f31da441642ed8c5218bc24042c587220d9a0a4c14905f2073a127c6db0b79086e10b82150f9a15cc459856e838f1f344b884bd117e15ca0a4c75d099215a412787a50741037e5508aaa8087010c41540c589161202021c3df0086071c1ee84d30cb21d8c198834d0a1a1c6438d82c5104a13c44a383e10f7e075406f84c9093e031435d86fd03ca209c105881106ca20dc3d28148818b010c0e383dd07be134c1988343128a19641a98181069a1c6438d882509e21f84062819d07b60f541f087bf095a150407885f9138a07bc4b6821b0f4a20d44a5893d0bcd052639586fe81bf0f741ef83d507c22bc2021c8250fc203140ce804313061e6416284f1038e251c1ea83e107ba1efc17684c90ede20bc20283330d761acc37e81e5064e209c3308639102203c43d281430292010407089c701be11a2199c3330a3a147c26a4333928e1efc1ee83e1038e20943f080c5033a010c3cc898305da13241ea83db09e2127419381ef03ea12b4078876f105e10141ef8adb15121da457940df89e20f6c1ea83df07ba037a193c6fd03ca209c105866f0c190bb61ea83df07c20f7457842c5904a1f84062819d038e010c1ea83df07c20f741768827058a2c1c4ca42ed87b60f541ef83e107ba22dc1768447105d0316062851d0a3e135213cc34d0665037e06f821387a60754547834d0d6d075615b850a821f1fac220865c81bf18740ea876307362bcc329811713ad03160e383e1128e0f740f186bb104a1f842788327095a03c41c183d507b6127413c81f510f2037c0c184cf00860f7c3df84b915b60fac2bd85790aee1a0c2f380c509a61c6c08783310a162bcc1a6872b04361e6a062c3e107ba078c41287e103ea21e406f818304160f7c3df87991306118c06284c90c1a0bdc33788270ede144c2db82130d3e070c531479b8f4a1c22062c3db07aa0f7c1f083dd0eb20314417844b104d0c9e13c8947038e0f841ee81e3104a13c43f086bb10f2082c26783d507be1efc32289690c8e1e9426487f701e203bc09e865d064e11043e68adb05060d3419f86a10f351fde1ef83d5128e071c1ee83e103c6209425c88790c76209c0fa80df03060f6c3b7882f12162c043b48af28f371cac3844441872211022a3c5070cb10fae24b8add064d0e86264875d04a62832193cafd0a8d0bb626989b684f30f841ee83db07be0f5445b876f105d071e0e3876f105d071e17687150e321c6c26980c1017e148c1ed83d507be0f842028279091203a424f89a70f4a0fac4f984b503ea07bc0e38967064e0cf44b180e3089a0e841d9816706090bb63b7882f104a0bb43cc81c709e2148c253879701d2065c1f588270c72135230bc42504de12022f3c38315b61a8400f83ce85db030405f83db0ede20bc13c83db07c203a44e88a8705d9129e06080bf07b609e2225c63b088f1fdc4c1442d93ae0c7c39443eb898a26cc25142ed89920f8417680e3020e1e6430b42ed818202fc1ed827885230cfc212420385220ce2021c82b00861dbc417411188960f8a021c947088e067421881a30336209c253842b034a10b42048407080a0f6c1ea83df07c20f743df894507d609e424180350a120a0c265833f0f36010c38d8719134e127c408404385060d3441284f10fc22a4408881ef0406179c0f2851d0416216c30e82ed07a61e22017c02f00851e6e1ef83e107ba1efc3cd865913fe1b3c40886e909fe1e92223c40507fe251c1ed83d507be0f841ee83eb109e21e40f180df058e043c22383e2909f0b1c20484c9018202fc1f5840507fe0f6c1ea83df07c20f743df845304f220941f180e901c6274408383a9104e0e6c31d86c9109e183c51181ef031e0522586c1ef03fe07a2585c0f102911c2638288b30e11129e20484a7127108060f7820103d118e631c875488d718a40a2411185060a1c088882508d6259a584c70d090117ce0f7820103c911ae4b1860507421fa43c980f108d61a64330410f93ae20e4145810f06750fae0fa83ea840707bc10145e783de079410580e1028a25342f985e715d92c1e01a868505260a1a57ac3111719129e1ef83db0f7e24cc4178799094d27ce26389f287d710e41f54a7191b21bb2511c82b1446275c1454a2390560484538496785060a1c0888a22897313c4096812105162b6c1a686bb12ce05240a684b912992a260908a6294e3275c41c810f0671298e41589d71072043c3294a41886a10e441c49ff95ea20aa4a3c8250c86202432b433390560d6c199445d88ba251a47dca4108ba23ea4beca6312fa27fa405c45d101509ee520845d04f516d6520845d0b6925ce531897d12e507e622e81f891e7117447948659482219247eca4111f91bc652086f0825325f4094484b92fa298c42546d192fa298c36847a792fa1e9a36fc97d14c61b7a2d6c97d14c616b22c3c97d0b0d12664be84988e5b298c396464194c625f432048e994c623a2005ca63001629c454446d588ba1b52376c45d0dd92c165208b8494df298c5374a6d94c629b2581ca41170d2c0641c89d706a60a0c01a850706712b6e145834d128a) (ReplayFast.packedGroup 6 0x27a2166c123024a0b344fd427b94be27c20fccb9f178207e4582857b0a2e21745508aa3130a06f44cc859304f62e345af8a3516ad225e5468aab14ba225c4f841c195422a8c4f881c1037a21b24accaa1154607040de85be83f70d6c564417582ea07ea1edc35704be0f6a35bc6b710551c3e5b5870f16d9251e379885c928b26244cc493d944e20842bd851710ba211c2bf897c91d72dac5b68a5f16111b9e24f86e70f710b36166823e912f268c396457b968623aa1f5c4f10af61ac41f54041896601042a0410d904207cc086463d960a225c31e49178166133a2dacbc10b691bb64938a3d06a629ca2d3c5a7039d0c7e1ad86ec862f2ebc5d88317063e20e2086c821007a043248ac5a30c1d05860b08a3892130e041bf89390ddd19363b8864d064e135224bcbb911c2286c4f5880a874b0e9c1d283c9092d163e41083f70b1d241e09281230a0e22e44fd481189921d8c36488110dd213e449f48fb9586156a479c90b1271239633c86811305236e415847d11b30d6c05e8507065d204637b86f90992193440883270f49230e0608507117d1c76092812311390d9e1b387cd0e39230601e827880bb01744fc468594ae29b220bc8db0f3910560c5878085570fdc51f4057922a0aaa02ac7bf018209ac58380350d0a0a1c01380550242015c20b8414917f02fc49c88b9931a24ca459c6f70df209b4499864d12720c9c24487a49153048c485489d8a0e2b1a432c29f130d2166041832105f9214e06087a0909f0b3c560484d93ca28b20c4c18912d51fae13687ea906f2dcc58247f784be23923f5c27910551f66383872c8f43098c583426d84da20aa3cdcb9317451e5e14f825a8ddb021c17d46d786b602dc197444196ae2d0c5cf885d0a2e18f45828b93123e2e8c50d89eb182a309443386d70daa269437688a910b2308c6098c0309222ed422084068f2702dc4f7478f96c623d43788b43173e2d2c47d8b5f175e2ec413d875316d61e365b188f50de22d0c5cf8b4b11f62d7c4d78aa704f5164e5cf899906662ddc47f8b0311c22e5c4868ba70b251e263968a808f0f1b1450c46f38e5a211a36dcbaf176226bc32546b786b602f4197421b89f2086a35ac85911521bb2220ca2710422ebc5d889af07421d4c4ef844110ba145c34fc86315522192155ca2710420aac5b94683969a2d7a325c753120d16ee15b86d28b531bdc3d285a914250aae5b58b6d0c7a0aac38685b70b7517a65b98b05172515ce2bb82f30ae516ee2dd8516825b12f430740e1830604b407089d68b77110442e45b7949a293c4ef848b05d916c65cf8a99133a2b0c2ad89bd152a2aac47b8b63157e2ddc2968b03169623f45af827a8b2727b4479458f92122082181cb9f17320c0a2aeca8d159a209439684f11312268c3c984250f0d14ee55f852c894f1cb45408a94892f0c145398592889300ec15282868137022c04d4441934226d42bf884a86072e9c482891f11c2286c48689eb182a30944338958847f08fc461428b932201fc181416b889205ac18242898516214c144440b8d6e20aa203cb951746163c57a8bb483f707ec0a243df8cc6198435d8b0a87bb1634237402d806600b21edc2c7068a02cc19d43d590c621921d5c0f108dd09e61a2828284df194c3798a2c842720943f4884c81872a845728aa28087010c41083ab0812174420388250fc21acc27885fd04f2148c1ef83dd0f7e147428f8835099220ac3d289a7018612cc2a081d504261094384861d0aba206c576826f0bd219721d5c76f105d0aee41286b30b061ed424040c387ba0f7c41583d501850a4626488c10eba0a4428e8a0c852313ec2b54279808620842fe88250b6e269c14888b904f218e426a42798086208441286b30c9610240d68ab707aa0f6c14888b9080e17f42db83df069a28442e8853b099215bc41583dd081622ec24b87cd05161c3413c88250f7e0eac37185cf0d061c1213ccc0f16da15243c88279136a26845cf857f105a1b645ff88ab14722d5c53a8bc11686289441382bb032e1e5c25386cb088106b640481ac857712ac0548a6f1506290c52b8a6d14fe0dcc32086d1155a2b142ad89bd16c62ddc5818abf0a5a2d2c5af8b73160a2e645d38bb9143627ac60a8c2511ce2214478851511f223f447f88e1121a209c54686df0a2e218c4328b9517462ed42488c031826308c41f86d70daa269437688d9115231642dd82bb122e2e342d846838dee22ba325c76f105d12ce25c889d08810a46021882105221acc41242919056192c02188210ba20f541ef83dd09661e3441088250fc213c42c18569052112ce02188210bfa269c25988448c9720943238043104217f42db84d48a87081c05e81e0896720943f084f1008620842fe85d107aa0f7c1ee878f0ad213cc06182910a8612cc4d34629948e209a303c3a90a5d18063ec89828a9312dc2bc8496852313c40618549129a12041488a108baf192c2eb45e789061db2061c93b068a030c141455f904217443d0855e88171404264875d08d21e94372840a8b9f18141cd87ed15f116de0c285ce8adf208430d858d0c0d15a6410861f096e1802020c04112cd0e4651c83908087010c3b4882c8a271d8c24f84c90d921ba440884f90f4a1e22110c22112b9142e4b786b50dfa082c35d885b09920e0c3f144b9869a0cc20a3c0350a12))) (q (ReplayFast.packedGroup 6 0x9c4fc410b904220b41fb878306120b64186860307e220e40c6803b153d03ae12283570446097c4a8844914e6180c42640e18b72156410689a0811f2094278882516d62db452f80b10e1a1ac4515404190560b1c23b810b0c1601040ae819b104a2084278808f080621cc207811d040a03ac10086f503d218ec45f81f515ce176407289d102d204f409f89d7107206f4140408f904220ac23b810b03362b5416380410c1620943f084f101c21efc264808f048e045441080bf117e241c48582f8822b21e4197820b0ec61b1c30e870104da1be437b8a79096622bc21082f3103617842ed88350a15023e410860b1056042c02084770336114c41287e109e2038456a84c9058e05743b787bf0242023c410860b10560b1c085819b008202fc45f890712160be2047c879065e082c0c181ff0ec60d4c363808d05fe0b640b3808f04da1bec1a189d7145a2a2408a811706360c8414383bb00760582047c94b0c3a15140b58107077606ac08b809101ba275c41c808f102605f40c0416b8992073c306860f07ae178412586fd02d612020dec2a9055a11fa0c0c03b050105ae35d810e82c303e423f412195aa132441284f10c72059436487a506160b642a28121065e1d8c0c086e88243209431d84f10a4602fc45f890713a2242c078882d103a160433a836681c30b1c23b815d0336114c1228401081a0d5c111825f14e6213c0b38933059a2c340b589d701ca16fc14440418216066c41584771042182c1c0837f127221e41028ad50b72289c0b0870703fe060c105882506da20b43f48bfd074630741d783ad156e12ac0548a6f14ea2a0c5198a6d14fe0dcc561855b168626f4473888509b613744da82c70ede303c2298b9f0f7e30b4278816b16ae2d8c19788f50ec60d4c374808d05fe060454681ab152a2acc581816d11fa10a45e08121144e12ac05488e714de29d4541888509b629fc1b98ac30ab613745a189bd16c623d44128a8d152a2acc58188fd0afe13c40b081830fd20b1c5cf8821185a09b44208a790df612cc4d08b8d0686275c51680e10aba2e5c24981150e9a1d445268abf174e010436f852d120a1ae435885171696238441d886316be2434403845c8243252c30e841d112e2afc2968b4b16be0b545c68b97174e2414470890d037a093c0f9892d068a00f41fd87cf10720ff4090424f90ba211c22041bd81221fa4551898513e21a740de84bf0006088428e847f093e0c6c12742d585b60b5438b898d08150cee2dc8a3314da29fc54a8a27095602a44738a6f1506221426d83731586156c26e8b43137a23d4616884110ba07e20c0c4c9104a18e40b284f90cf219d433e86810f4a24fc2f0868a82d724e420083570446097c49484b3085a0cea0b2c6c90b4d057e36486e882430484140410b8eea209441388210c1620ac3028477058e1efc278863902ca068c0d288bf120e2634499885b095e1424265810b048e1bfc37b86b7065e144c0b1410b8c1620ac16381a3117e06944c68821120e24cc257850909062094278863908ee1dbc229810b0806103c2f9815f0efa07940fa816b06a6258c3b5882c82d70b1c19d816b13ad042e16381a3117e06944c68907126612bc28484cb006a120c22986c906161f9c41683f70f060a1c013810b08fe29cc0c0835b00a905963ba8a27095602a44738a6f14ea2a0c4428ab709b62094413888715162a645578ac30ab613745a189bd1042182c415860516ae2d8c47a8477058e1dbc6078453173e30b42198bc10d6e26d42dc8a3314da29fc4fb8a95157e2acc2968b03169623f45af849b080621cc207811d0402245c4d0885d127a211c5828b99174e241448f8a1b0a4e05941d38c1d121a10dc08e88c301c60be221bc879065e12140b0835303ea290441c8bfd086e2e34220449b90560b1c23b88210c1618143ba86b7104a209c27886390f7e126c12383b310de230c09180e305f121be19787630a261bdc30e449b9042182c41586050992209c3648825058e11dc22987750d6e1f8421984f10c721efc18582d910de209c26486c90616209431d84f10a4622cc3d785450936023417d894b093a0df448a486f865e1dc428947e789e218e43b5416588ee04741008453058e10cc3be81650fce047446180e305f11f9e197848506a6288224dc8270d92126c1b3454588421d3c384841b0b790c2e2a2830506161d8c3634605904a13c412f835708a60b1c1228a730446181423b825f06ae2422302c9330c0a209c364847709e2097c1638453048a0d5c17d808d14e6088c3f488ef065e0ce44618347145a068c09180e5084a0c6c3a9847f09362782302c82d0c0a0fdc3c184490b7e11fc31f828906361fb451647e394820e62002c72d000a2b5c4ef46e3905a2ffc36c83028a3f147c30e86e30fc503ae23b819b0dea081446189c901d6229a302c4770fce0cfc0d181a5153a12ba1ccc82d0c0a21bc1cc40b981722bfa268c11b14c9112e3f0844a838b208408e81c509a11a2e34586bb0cc51f064438a8c8dcf251c28b460b8ede20ba2c9c9fb03c5147e264851d0a3e16a4373860a87c32a845518299837a0f82101c35704be0a6414a8a35065e1124101830514e62b742918a2d0b261f0242ec9a1144e20844da857f12f9164e2bc864a83f3211c52e8b43157e2acc2968b03169623f40fc457b86b6) (q (ReplayFast.packedGroup 6 0x26f43b4882d022a2d5c5b188f5099220640b083f70db22ffc41284f10fc231643df8c2d1462242c42e8939106221e437e820b03061aec0878055031a141c2338a8d065e121c0fc8763181e16a428f405d8a6a1ca202cc4c90b521dec3dc40578c162084020802710561da4416881907ee2094278845b0fc21efc434814700ae2304196832b04b205540e689fb0e3a121c04483b30ee213540d384c70301015e410860b004e20ac434817f0ed220b440c83f7104a13c43f0805704b207240e98995006a14241418287028a027c2658163064a0cfc516832900aa022c501805c80af20843058041004e20ac4348769105a206422d805710e604741028163121605ac0d380890161015e410860b004e01044158769105a20943b9881907ee116c3f087bf00ae048c09281cd13f6121c04487a50ee213542638181034e0ecc44e832b064a12d202bc8210c16009c020882b0ed220b4238881908b6242c0b58057065a0cac135898d113a022438b83ad07660e9c33381ab07320b6c048816d00f201ec1bd40578c160104013882110561da4416811502d62a34485886908e205fc1fb845b00ae022c1038a470c0e28240f583af07320e6c0f7816902f9015e51384ab0152239c5378a751506221455b84db168614544d08559146629b453f83731586156c4de8b5716c623d44128a9515662c0c47e8a39008220843058027105611f43b9886902fe1da4416881907ee2f04278845b0fc231643df8c2d10ba13245668055157e119c283852d090e02245a587a516be01641a38325067e109417d8057076a2c1460786e280b30a0c19b8add0ec6271c02c882314f5055641083f7118209641a2803d0ff607cc0478595013e022421e805c828f21a440c882107ee04740a382590392265401a81550a11051e1028821023a21cc434847102fe20641fb845b121607ac35d81ef031a069c5738089131a119c01a814712ce03c40de415582aa05120dec1c30cb90636412863b130619dc331405d80ba199a0c0c63b130619fc33d8a1280f701ec222417d827a259a0b5c82d1042242c1fb882509e21f84472863b13061dd433b8663103a1aec07889c9139a163c1cd82070a0e057c1d24161823a23cc05d4059850600d402c824714f5016644e84670a0e0c944a580890e2e0164144871305fe199432582db0b79015e5b9827b00ad04fe41582b7022f0cfc19b411586ae091422d83f710321c7448588531139042e3fb882a81d720840f9811d0efe26b2058c467011b26342844027904a29d43058ab700821dd4013882b104e221c51384ab015229bc5418a8b15322abc561855b168626f4473888509b613742258c0f18b22084616808d056e0b245c689070ed220b45ff86d907ee023c3c189a10ab228cc5368a7f13ee2afc2968b4b01620fdc15b8b8d173e0a5c22483d30b6902c65ab8bc10f1d023e41083f703e62304575898c811b20942788a750c162adc02080271056209c4438a27095602a45378a8315162a645578ac30ab62d0c473888509b613743f0863b13061fd43f8844b181e2aec62c8821185a1da44168bff0db20fdc5e086b70b7228cc5368a7f04062d5c2d88b6b16da297c047870d02d5009e55b8825104e221c51384ab015229bc53a8a8315162a645578ac30ab62d0c4de877511ce221426d84dd0082112c62c860b173e2084616802710561da415b832d065220b45ff8bc1171a1b641fb8783118201644d083d30ab228cc5368a7f13ee2afc2968b4b10922d9458188f511fa2e5c0be40278c16010441288270c762adc41587690eea208441683f70f061dcc3b8886908e211f40bf87e113061fd43f88abb089631643df84f101d62d5c013808d0ec60d6c195832511820a24193864d106a13143d283eb117a1c0c2bc870d02d602c2046c821023a21cc51384ab0152239c5378a751506221426d8825104e221c5458a99155e2b0c2ad84dd168626f45b188f5178213c441683f70f061b645ff8c0f0c761f845cf8c2d027e0e9c1cc839b0b9e03c407486b9103a023c3498b7706662c0c47e830311fe2c144708b7310162d7c4f58b4b143614b45dc8abf174e27dc5cb8a7f171a29b419f82d914661b4c33381610b71009e410860b104a1f844138abb105621a43b4882d07ee1dd43c184f101d61dc43df802706b604840af4027944e12ac51c8a430152239c5378a751506221455b84db104a209c4438a8b15322abc561855b09ba2d0c4de88210c1601043f08abb105621a431d8769105a0fdc3ba878309e203ac5ab8b6311ea2f0436c8bff08fa260c3fa87f10896303c62c8b9f185a009c1d3823d07320e6c2e780f10d722074047869316ee0ccc58188fd060623fc58288e116e6202c5af89eb1696286c2968bb9157e2e9c4fb8b9714fe2e3453682d91466295c33385b90106277a013c821104a1f844138abb10d218ec3b4882d07ee1e0c27880eb0ee61dc43df82fb14e60c140468027120e121c08a84d505b2130c3648397142603c408b40278ed2208441683f70f062064434847102fe1efc0858115004e03a41cd802b07520724071417d91fe2e9c24b416b8d7228aa0b0c087131904fe3bf882107ee29cc4cb86ed08fe248401d80f114920512090c4ff0a25045e337881c822b209c243831f0f4a127c3648545106a18541b3402788ce263401a8509050e) (ReplayFast.packedGroup 6 0xbba0e3c1c71055164e04484288b0b03f40c640af910e27c4413800315b211fa028c0af006601422c0c06300da06a2062c633018a03722b5c4c90eba1b24282856a8abb12bc219455b83ee231a2a8c1251461153e3db8a5086471d2400183228a8b20ac1ad813e8a5b20943f084f10cc5149641483411335079610586c103c904c613481308a4305cc077814c899f082c36481ae897727ec26744a38976128a28fc83705e61c345b5451d88b62272222c2690889145e56e854a8a2b20bc1228918872315641c8450992e625f4410440f848a14221a3c3470da50fe6516823505050ec635d86ab03c507a60f48a4d015212ac5138a2510fa293a1c0c82d07f21ea21a7c50707610146008805080ab16b402a42d1913e0b42048c64301210b3e290840e852f003c14b419f8702067c4e842418d0e209a0d2c25d048102ae16781a5015610f20fec1fd069d09d613a89348053003c014432386462eba289c33f125d144600e801901b9142e011801f01b9142622d82fc8827094c12a86a30d4a198a16bc4a90fc218ec2094159820e05643094099811202644284103905e116c3bf409985ae0c02012c103004a0262265c87710410e461c884ca8123202432b406980d201840d440678122019c0d44323976226bc19144f58f9a120427d857089d720b425480770f2a173a26ec4dd10490fa61b5847904e60fa2273c829068201d416f44dd89d6224a26dc6f914a90fae415835f07d513364698677108509061208000876f1dd43b783b6883f107c2138700899728e44108a2511561f621dbca4b076d12fe490847e896b20bc22a885685d70bac5d744a188ea20aa24dc82d08fe08bc31f405580aa14ea1facbb7092106fe4f18824836f2a4c4164081810206dc0df8838869f0d3c1fa40519396014224bca7f137e2a6c4ce44958a461962249c50713b911761ab824514e5112e04189910ccd01562ac84d714861a14540864100aa2092224c75b0e3d05d60ba8820838f0adc0e3416d951a05b206ec9df104222aa04ec0dd013a06a2222c33f13b10cc6198882a888724e44ca80ba87eb0fd44e0444188e211cc41c4437904a1f7c330442d840e265443c43bd8b560ef21f4c3e9126110a641381010a31103e36285cc880f1bc447f4331815a0cc2109c4f1042504c6098847907c90fee3b4882c87d702dc19b43df815a0cda0dac1b512d50f6e23f85bf00960a72069c82f181e1b6406943bd892a20ea1dac9f50a750ece55581d8876322e423343af86a6258a1bdc55906f50eb600d8019003a26b21d4cb7704010e9e35d8a2a874b07d446343a395be221c412439b904a212c4438ade86ff02cc4c7437b901a1a121bac14b0b2e29221b7c82b08ee220c48b43678e6e1ce437f4363868a25420b5c5dd10121aac292816a8677171c316854e86531b742ef84d4864b021c333430d89f21a32115c22b0aa1072e34c81ca861718bc307416783ba059a184cbb513710c164ea8b628407080c2d940df89ce1c92002c00501bd0c0e4fb853a85ff1894313883a85f3126438342d396ee07e2168c2d105a624e42c942f3906e02c452f886313e22b7a176c4c90d9213d202ec05d10590b665d48bb885ab29340c78a4e800b2a344138897000a2972166ca4d05da293a15dc82b06ae1bba15cc4bd0c210a5e00b801306e900a60d1801300510a2635685d684f720ac23c88ba84af23c426e424f89b61372125c4db0a2908ae36a859c84071b542c24201960623f20fdcb03173107e65818b9683d3133453740a9815229ba0eccac50ab5075652c8a6c83a3109415d41cf8dae20aa0e5c8c507bd071e0fd882a830f07544154185830a061a0e1c185039506f6187845b056e0d5c0428245060d06ae1028a2e8103007c040407980f220aa051c4e50c7100b6051802c83430dbc115418d877a20ba0c1c2b908850606078851082ff101c4a940b9824a02e20a3c1470a2d047e135811e82fb0d8c3d5416f833e06844c640f7807603da0b6c6df0a2d047e08f8afa82d71b0431b86a680cb069c03281ae82d32aac42a405580aa2b320b3c1df038d058e27d851a82c31cb44184155908e16dc396414794ea1b7a0a2c1d103b2069a08ac357114102c65ba8b04804f009c4048825004e190c412865680f711dc1ed4079858e11dc35b405d92c61f8a02cc82103e6048c57540578332273a02ac7c1155501060b781671071009e02b860b10420104013882b0ed220b440c83f70db22ffc5e08a27095602a44738a6f14ea2a0c4428ab709b62d0c28a882509e21f8462c8c2d00aa06744408199032e09644ca89fb1272230420584b3006a1e8428485ff13420cfc212828716ae058c0c683830f6a12b42ac8b8d14722a3424080f114661c1c54c89a314da19543968ac3159a156c55f89bd0a5a1e346078a5b07620e6a02ac0570c162084020802710561da441688190db22ffc51384ab0152239c5378a751506221455b84db1686145441284f10fc231643df8c2d022a2b540b08b570b7213245198a6d14fe0dcc561855b137a2d8c47a80550bc2048c09289fb1272141c2438879065e082c3b188110dd218345468a9500b2303c19d81f9127e217412b82530942017202aca27095602a44738a6f14ea2a0c4428ab709b62d0c28a8821004e182c020882b00ae2b542dc8a3314da29fc1b98ac30ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x572161c2c304b91bb6132893683b32a3454a86ed03b116ce55885b30d0118ce5a586ee83f32a344138b431596195c0fc86330d022d2a386c0ad0ba51b463c486d08e0f1e240b046ff8b3202c231ac82f08b618d2377c60103f102de05b85448ddb29d437946e38f2a056a36fc269067e2492050c827010a2b942c080a0879320bc1e4836d01f211541dd4573884a15cc24046d79472104c3d381d48dab28e44da89a10afe1e9c23a45cb904a29d431d8a7f0b951b4654a86808d872ebc5d889af07aa1d4c554428d84660a32360c82f06da1dfa0caca4d149e0b540ca80dc8d5b167453b84968ab32d2c2ac417782ee1dfc23f46ab8ec624fa354cadf0b66051a353c34d067e1c92352cb4d0b311a8e10586c303c11a7621d855c8d1b15fc24c4475936a1ef40ea43ed87da11d20bfcb9f02fd1a2e1d48287040119ee23f85bf09350ee641783c9077119560e785cd144d126e1a2867a877303e41dc413f827e20aa209ca390ca90e7606286f283f30b4c0fc828788be2d7a06fc8290e36037a131c29f045e0a1a0f6c4b70a81078e35d86a903c5075e10586c503c107563c4889508f9073e209868503aa21fc2da416f88ee02b2063c39d093502b60b78821018e0994056826b0b92097c136834503ae233c19a876303da099406381d704d617240e78345015a0cd43b187c504c507b63db86c5099207b449f468194ea1a0441242638d8a1324131468782c21a06558853b110e2a34379437590420fdc1ba41d7818e177406386c5104a031c32181d682df031c2e88809104a1aa4321816f12ea1a9a0b7c6c5018f11dc13280ad04d617244c6816f04da1e143ba87d30faa001c10580c703cd19f62df867b80720a121efc9b50afe1e9a09fc35704be04fa18cc3df10550c4e4938313063228f219dc8290fd21c9a17fc74305fe0cea33cc4d7137d19d62da86f28ccb08bc3cb46358c6a20ba32bcb4305a607e44cc8b5f0a162b645a5878907690946128868503aa21fc17c46558c92290c0ea85cd144e0be21bdc821144a22ac1bd421391d2084a113c4c509ae22142ce82268c17131426b8885137e089a094c649025107e65bc81f883f72de40fd420196f20802304cb7703f516e64ea85b88c0327545b245d7937a16e22acc9bd16c9076655681d88a772ab429d41e983d22a0a284c1e91509002e0f4800a815302a454144d781522a12262c0a90015128e284883089331424423447d8a122a02209c55910190b762ac84d684a312644064171842a094200ac01502e100de08e803684c703b4209425d93f6182a11fc7e105b9046e12e823e80a3098c02840e38236038a193c2c9094508e638d8326803b08e400e43d183ba1802128c2510b1a1822167c47d105502965a180a484272214109424f83e6175a0d6c9750359089e47d824e84270f4412740e18eea1da42a640a5904a02941258ab7012102960528a27095602a4005888514ea2a0a052c82b059e02a426b8499136a07a451c80a5095628940f9803d068a192c4128a7511d2084c07084c484272adc2f1824b055619540ce88250d6609644ca8283044e08a44148213105919564138a8b110e23b2070c47d10120382167c00b14ea2a0c442824b156e0b3c4048ab6859f209432182ce8c9f121c26a41c38df2070a325c033025e0136135804c8c93126426b44c58c860b3a0e1c4c5038518d608088a48b3b209c54588870b3916ce06185110c6a16ca0b1c69502c514861fb85208c7f2ff43bc8bfe8c7b10f423f463982a20632071c0fd01c506fe41284f1037d05b6368816c8c6f2d5c5af8624874712a455c416d874605b21b1c363105518b613685448c4f20ac1ad858a838f0d040e3448d90260a02039c07300fa0b0c0cc8a0688b3116424643398e460d3419c4597858e165a312c63d106d10ce2508379086502c641b80b108be218a311c8290e2a2002193c64f064d11d6134847507c918563b186d289470054009879284ef12c4251418384ee060a309c82f01f20f241dd460b932a242c233460794a2232450546058d761aa40f3447b840611ec11542d785ae06ca16fc5fd0ed9010616f82e502260102300c21914cd159e08f8466832b06544c845658aca159c30645e78ee213543b985e68aeb13242ba45e3823a19222ecc7f10c01175e09386fc8b9b28e445585a887a3125c47d436987a20da430943918722211a2e5ca8d152916e647a88f708be2d8a2dac5590e0d15d63ae8574819f033c04180cc800b001429d45a994861a12170c82b131a0d1419840cb9052032c170409b8136209a0bbc3710b510076011801d02ed132e41084cb0282062c57645ab832a188c410426184c216aa179c59905e5136630f84d88b3b2a64557434f8b46172a179c59d05e508b63db8a18818b18d406241778c0608b43cb4171844e0d3a025c04b02ee05c2276c8250c86210a0b1c4ed02c516b641083f70b5916ce56c886d13e116b62d688208b631f6c3f789828b5b21ec49586030076052a2d5c3e7116d16a607389648b4f140426a4595869600f4491457787ce010c1f241638aee1d140b1456d80761eea129ca4f149a2a8455180c30d3a167a01bc47f124e00dc2ca424984a615b4124848085bb20a43f687df13b60b722cec45f106d147e5af88370a3e2db2057c0c3015d08fe114823e8b2f114c2f142ef8992) (q (ReplayFast.packedGroup 6 0x66055801d01221dbc41780d1185a1b643b48bff181e237c0528a2509562adc5e080490032007c24589af14ea02a42ce88fb16861e5c051871b0c71028e5ab8a25095629d4054859d11f62b2c4138a17173e18ec3f088210bb2267c4c187f501960ea447f88e1121a0864115817710ce30945708a1b12f60b4c3048b8d106e09345af89b505ae2d2a024c01d1042012438d85e680932f04055801d104e285c31d8b570fc202443b7882f01a230b436c876917fe303c3b9877111be029451284ab10422adc5a18a75138602a4554859d11f223ec051804881972dac5b687110255028e12880a30c9626d2024cb571596209c31d87e114ea270c53f8aa906060ea45a582870d4500fe11c85e6803b1dbc1a288290f4e00fc1ab825f003900fe5c780ab014a024455b8a75144a12ac05486c10ede00fc02489b504a2125c47d87970de229fc05983450ed611c423988211052174c0658bc1105e116c08089550f4e040c5ab831101a230b436c876917fe303c46f8b43159606d41f18820836b2e7c47f88e1121a0864115817710ce30945708a1b12f612441698b6b15520ab45588a950b9606d218cc6af0e72136a11ec49109c106d654686b309b902364868b9304320b642114049905201bc417845b068a1e9c059854500920964046898c81472084051876c807f2e3c05580a501222adc51284ab14ea02a42ce88fb0f2e1bc4413863b16ae20a418883450f4e1dbc41780d1185a1b643b48bff181e237c4108bc1007e1f1c5a18acb07de2e7c47f88e1121a0864115817710ce30945708a1b12f60b4c55481b50c7108c611e8230807f2f045c780ab014a024455b8a25095629d4054859d11f61e5c37888270c762d5c4148311068a1e9c3b7882f01a230b436c876917fe303c46f882116862b2c01f88270c7620841a2823f09521d542f3403f90662e7c47f88e1121a0864115817710ce30945708a1b12f60b4c55481b50bed00764178245082200fc1ed83c7003907c6241899508ce272407d86bb01e21332095c70f025623aa065c82f08b604044aa809101660d143b5847108e6081441482b70f4e20643f68981019607c44e4819704b2265418c80450dc51e9e41482b713611dae205825901751bd6039847e890b0b4c24246e78fe600221cec0af07390f7606e83dc85af0b5c18146c18d821da441646c190561dbc41788191396121c2f3882085af094453f41a781121c5c22d8101132a0b5c0d346a391c22d7c486883704321cdc21146398bce20822fbc5e71041174e11987691059035e06b865089c323fc3d3448592f6108e1158a1b0ed5100e0bb822a87df20841f1c5010bcd0f7605786e6871b208401e81f3023a04340a581c5071a18e2158c7630b1507de21c855a81571dbc05541b58d2a1384462414f818a16a2097c4a3156104ae2fb83dc8157024409781b50fa6024431d89ab105611dc16380b3065e0d641a98ae304da12140f881f7105e114c1b686c10b2e0f8c1f78963000e290410586a308062554095803f029e02ac158847e825f04bc41342b18562108a0ddcc2d10cd06d641582c71105068e0dd81b4825f081441584770166068c37a812b025e174a0d1c477040a05bc095c12b034621821eec69307b91ee650281fa8f6b281434547a791c21e9a063c82d07ee031a3d5c3110f1f240416c859b0f1d1e36486878c8f0b08643c247a9974607742f4412984a2255c094477992221de23b5cae10ed51e9e4bd878e8f4324443a686d918191cfe601873e8f2f2d0c2eb47938e4a2e8c470870b0f1f243450d878d84322b843c2c22b0ed730943b5477f91c2286c3bdc90d15c21de610c8c2504061dae43381768b5f16bc48747518b5e305a3a6c9eb121d1cfe4f58c168e4b2e9c481470b974e2eea262c4c511d90bfe26288848017002c442421998b2244a108cc5911b905de62c8a70811b05dc417400d801a02320b8c73f05fd005e10c8170802b005c00a4037806e208208bc1171055012610880488a43047429046ed8e4a20aa34dc69b10490c36186882684c30dac130464188fa190215fc2bf0dd9128e23e84a280a30034028447d839e11f2204c36b01a3102406846858f6e1c2a094c1290d091d263788900851b0fdc14644d187361a7a098c19706e2134208bc25f022d029e41083f704c6029a071c1a301c503461f38130814f2b4c23f40498116034402480a706b60332252c0fd09491d1627b81b6855b0f8415685c4873b0e7456f46279056029c313431f863e119a3a1cb4d0c6e2a920dac1b50b7d1476122851c8e6f2e7c48f81fb174d0a1e5cf890311fe2e9c1888b8d0c6507ee304828703f51cb65468b57173e126c3798b4b0a3e2d7c0fd8ba7123d08a613282288e4b0d6c51440ab88ee0b1c57180ab131908a601e83f7045209e20aec47702b91c8e13685948c4b26544514585905e0dc42c24567969a2d7c312452183e600f4290424d856e0d6c12643d19032159a011caa307a22a82010c02300422ad20eec1db03ba23aa38fc217043223aa00dc01900362ad2248cb430c6505fe0bf8490861b1a541864331807a0d2c119859511221fea056c0ad06611c7656f82f28d371a6c2c6865c82bb0db40ae471382c21a02058c0b117251b4649c840a89372a34368443b84be0a9424d43b383b2221c1d941d98f1207620aec2c10876) (ReplayFast.packedGroup 6 0x1b643d542d791d60072165c9a1039e2b3c23a42bd973e0c444bd42ad934226d42bf8498854f15e415384d8855320ac1ab85468533268414c42a585a618cc010871f0b6e126a14cc57f025d01964148b8f05a6019213cca8d1342073c4da8acf08fa09e2146c49b12ed01964178c0f0db20192129c82f181e1b6448680508307060c12e4217857a0c9200ec2d30039076e56f8253028d04be38988ab04a6289c097414d83b6085c0a64241904e13f434a824085172114234428982460b4213cca95000909d618882d883632d342b381b084e725ec06541178b82045a0b4ca25134215fc2518821156205a455b849905122a320d2c0c1127217240d24261968603aa065c2cf019503ae24880ea84b70cfc2dd42518a921202118cba3003617a2108c35f022d004e10780130241083e1ab88190a3906d615281b481d72d2c4bd8b5f143620dc3cd80ea841b07ec032891d0f2507f61aa865282370dac130813704e60d5c3d68659023624e2096c62f025907c637084210d0907261af824509250716269871506c1057e51c815e82f326840bc41b580760a32075c90113a6238407541b393420f7a0aac02102a906c63dc8152834f02fc0608120831b1bcc44a8108816f02dc4154179936a15fc1c8417596ae23ec565849105a62ac4011899882bf208451288ab0ce9056e2b38b9282a72e7c39b87250efd054611a85bc829b120427a84fb0a460ddc36340eb980603aa095c5f50db9048640c825c80a320b45ff86d900a104264d0868c8093286c0244103856e11e436f40fd8fea1d8207dc6f3112a1262075c7510b5e1e1206fc7b70242057a069c82b056e1bb2068c9d307ea26bc34f887081972f043bf40c789820c2a055c2dd0ca900de5c788290f2e00da051c23108fd02563fc8094809320bc60783cd0f19011628489be803300643b4882c80330064415403789221bc403240198ede00dc41781010122081400c81f3023a27240cc895b0166116c114803d04b20d1429083f704ba09e42ca80450212120c11a882908fe1f8426a823901be012429f852c812b1c543eb407f8a7e06fa01bc76f012a20bc01b807f114a03f400c882b016609d42838362812b1da4416407f905e209c03f87e1006e18ec4cf84d3105602cc1b1407f806e20ac059813f105100de3b78091003204740f9807f0ed220b41d6882f0db22ffc05180ab104e025450b8b9f144e12ac607803716ae2adc052852107ee04341e980f114ea02a42ce88fb0f2e2d0c2ca8acb171a1bc447f803d01561f8431d81f3023a20ac5e0827b068a238461684f112822434330848b04321a4c4758484814700dc167882b01660d1420540a191c230b44bd8a1b0141025604a87691059025641480370b2a006203fc827007e01fc00c8829006e165203fc769105900de3b78036808301644c64037806e1da44164037905602ac4138041142e02542388473065a0cac01b8827007e010201bc059131a1dd400c81f3007a04740a5817907ee05d408683ad0a4220bc03f844d111e1da451e828b0f2a031c01b83130726028a03fc0eb132201fc18040a38552096a020c0410ed220b2020c82f0082025400c81f3023a1484415882904660fdc1b8832d131a01d42738525070a15b2020c0410ed220b2032cb9f06221382020c829012a00640f9811d007a0fdc1198041105620a4119801907ee148404a882f104e18ec0f9811d065a09ac3b487710ee61acc032856d01d22634243876c808301640a5817502f220ac414834b08e60cb44c680750082283a032c829069601dc032409590561dd40488019012a0dfc08e80b30be6245c13580a3068a00f410780b3105e07cc08e83f700b20e340e2814b0ab6141c0a88335075e0632051c769105902563ba826901222adc00c820d136a192453a80a90b3a23ec05588270c7602543f084f108ae1da4416852106662ffc4e188eb142e2e7c0528797185a0dfc1058b571782028c135826d056e001c38d871905bd028e5c686f111fe23840508a1b12f60b4c5a18aca812b024400c80b310520dfc107811d0be6245c0f9858b012a1da4416409586a620a401e882f07ee07f4051896300ea263404a858502a60532050cc0f014220ba051c35310520adc41781fd12fe258c0ad40a1905a2ffc36c877a80ef20a403b830f05c900663ba8018811b0d74239845880d30c143da401980321da44164019803220aa033c19d0c7610a2032c4eb14f901466018c2501a6084441f817708f501260348067014100ce6168778803b240441b88e10119006605983450ede00743f0801906ae014412f88ad104e18ec0958336803302ac3b7882f0032040422d809101661b04102801d10320d14410876b00920214068806500d216040e489950066283a024c6c10032007441080a301561dbc0488205105e1f8440c877311be18ec02487d7134e120c0d3899508ce272407d86bb1169028e05186470bcd028e05983450ede20bc0808103040a1f84065848304d6135402284e901462312095c82f0596141c4cf84a481a31dbc417810108b608143f0877311be18ec02487d7134e120c0d3899508ce27240d980fb0d761a641d540cb812220bc1028819034e265423389c901f61aec45a40a3905e116c23f82990c261d9c0d882f505e2096419b4049840a1f8433b8a3b095213a438b81f109a9))) (q (ReplayFast.packedGroup 6 0x81c04587b308b60d6c451811f00ad048e1ad88270116081c3d9849281af2adc2bf89b51342147c53a8498816b058409040a9904e081412c85931319027609480aa80cb067401a800d02ae0dd202ac9fb024a048c05f82a880a30c340968480806f20ac0288037003620bc412826908f202f4259850d06b6200419787ad0ed220b41b5857680a320944158091156e1da4416882f0db22ffc2bf89b5006e2e3400d8b9f181e268416e8409147202ac36b84d706e60bfc47d825701522d5c3cb86f11782015400d8769105a02a45e08037171a268416e882f081202ac26b857f136a1b5c1b982ff01222adc47d82570f2e1bc45ab8a39036609a423c836b07ce2ffc5cf8c0f024e15dc1f2840507fe02743b4882d105e0dac23c801b04d2049c2bb822f01522f0401b8b8d13420b7420480ab09ae15fc4da86d706e60bfc0488ab711f6095c3cb86f107ce1edc5ab8a390fc218ec3648165168600fc5138051016a08e43d286c90992134c38c89a705ca20d424f827700c902d64c187990cfe08b2028cacb105e1da441686d917fe15fc4da8037171a006c5cf8c0f13422a2c1818b4b050e2384486816917261cdc5d18a1b15c201444e9817f175e2ec44d7875301ba134204ec827151a0cb42488a750e4a063447081a70dfa102c0fa81ef067a09f42e2831716d62d0c56f897b169618dc1ea8a1b15c205fc129405590422894455805516860c145a5828711c2243401f8a8d028e18dc5c987371746286c570809d00a102a623c811b105d027619289d281330cbc3b18aee80cb20ac23c87e109e21d641f280df06ca010c3698481046a0d343958339084e1c2201bc82f0ed220b41b58233003620ac23c826904ce04dc2bb401b905200dc00d82cf10560cfc069401b904a024401b801b06b620aa00dc82f105200dc0bd80d700ca1da44168bff104e022c10387b308b62adc3db8b57171e268416e88990132090c410837b016a174433c860b0c5a2d0c47d87750f3a1e5c56583fd0de202744158829105e116c6168037049a006c1784065956e00dc3b4806506b620aa032c82b105e02a4414803713420b740bd80d70c76060c1bd84d705fe20845a1824b0ba21acc4168bff0f6e30b45ab8b8f056e02f455e862d0eea1e741fe8a75092e23ec3cb8acb0de22f04032801b1552217c3f684dc830702641ad882a813320ac22d882901162264123882d07ee08cc3db833f056e02f431684c90e0a096c1358259024202641ca80f70ba902a64438183006e20ac1ad8829105e20b41fb8233006e0adc55e80a90eea1e0a054c0d713420b7453a80a90b3a2a2c26288fb04ae2ad45c7817b13420b7453a80a90b3a23ec3cb86f1105a2ffc6168b5716862b2c178418393420b741bd84d70d5a23ec06b888715161314416882f0db22ffc6168c0f14ea29fc1818bc10655035e01b8829020620aa04ec82701f2027406b81a882f70c3c414412f905a0fdc1124037806e02444124037905620a455b89a105ba00dc05584d7136a15fc36b837311f62e3c51c81b3025e0cb424882bd105e0c445cf82ff04ae1e5c37888ff0ed220b436c8bff181e05ec607882f0ed220b436c8bff10520c445cf8b8f13420b7401b80ab09ae26d42bf86d706e60bfc55b88fb04ae0c2c3cb86f111fe28e40d9812f065a124415e859b121a2a3441382b7104a2f044bc8a1b017e030453a8ae1030605e40288821144a1aa43a1417b985a032c5e0832a825f1da441288870d9220a41888b9f171e268416e80370156135c4da857f0dae0dcc17f8ab711f6095c18587970de223fc417882d0db22ffc51c81b3181e04bc3db81650d9220a415b833f099209a430a86c709fe13e43d28799127d04be6168bc102f60c4c065897b09222ac409787b7147222ac2e886410dba2bb42fa8a24825f04bc4104313905e1da441686d9104a2ffc55b89a105ba00dc05584d7136a15fc36b837311f60bfc51c81b3181e0cac18988ab025e2082189c769104a268416e80370156135c4da857f0dae0dcc17f8ab711f6095c51c81b3062504be53a812e861720ac1858828865b2a3454a882709362ac44128511134607020bdc82b04da1bdc06f825a82d315fc4da89a115160c0c5a5856716be0e6c41b850b128900de46f803682c326542c940378afe26844da8129156e0b741968769006e1da4412832d185a268416e857f136a04a426b8ab702d22084513817b0b0e0b2c53a816106e6084c1d98bc1062500de4138a8d0cf2182c47d8b8f105a18d43cb86f116ae20bc36c882517fe30b455b8c0f16862b2c5e0803700ca29d4010871f14fe02bc1da41698ed2209431d8887105e20b436c8bff065a30b44d082dd0afe26d409484d7156e2e3c4148c0f10562f041858b5714ea125c1098b4311f61e5c56580370de201940b4801b07ee1dd42f3822510be13944cc87ed0b050cb6415882f08121da4416432b84ae00da133c18704ce24e2034cb5700d1072e415811f11b505ce28f820c823305cc0e58118809b1dcc3b885e7106a00fc24388cb0656272c2aa851700990cae31288268627303c417882d17fe1b6418943258d8605fa189c03714ea1a1a187c82b061728d4434813e86031b2c24a42f595b22ac2178cbc100c90b9636484f904361ba424a420d973e083216bc82706061fe45a5824116be0b5a16fc82f181e) (q (ReplayFast.packedGroup 6 0x1b644128bff185a303c4d082dd01060d6c02b808b11aa07142bd8a39015629d4082847108e62d5c022860b032a23ec3cb8049144e16d424d86f300d20c145a18052810700dc00d8bc1156e00ec5468827105e1da441686d9104a2ffc6168c0f13420b744da857f013a19e430588fb0092289c13c85b914ea0ab45a18b4b0c021a2c106805316ae117c31a88371472076c2cc4053969605ca024c71b0bcd00ee4128091006e04a405e835b0ed2209431d882f105a206400d87e109e21edc01d82cf11aa1f9435b8983059227ec024805301e203a440e88db03962634349866b0cde00d42598617018e0dd2029cab713420b7400d80370ed220b4412882f103204a401d863b0fc202f416788d51306012451381cf09ae1adc16489fb14ea125c47d8a7f04260d6c3f28b8d133e2f0444383f709e21b645ff8c2d173e303c0a58a8b060616e43788053105a206435b82c913f602f41ad87e511aa209431d83f70fc213c4122825f017212cc13788891002109442c854d0105014e5ab8491060a1c940d880cb15be25ec4d783a101ba1bcc2da8a39023224841e94049817a0d6c16787e511aa18ec3f084f10d6617443db8a3b0bf62344335866f0dba17b41368619096613040e8403b806e1edc0948ab70ed2209431d882f105a206400d87e109e22ffc61689a105ba04b451381cf09ae29d41098a7f092e23ec02487d7133e014c07880e901de234440e86bb0d2619dc335866f0ce60ccc18185b900760adc164850713f60f442418035099213541ba860f107a18bc298861680772f0405e835b105e206436c8b9f181e04dc03488ff0d6e23844868219045605dc4338c2515c2286c4bd8491171a15144c6803b042d014e00d8769104a1f8431d80490fae2adc4d082dd025a289c0e784d714ea125c47d8a7f0426221c01b882d105e206436c8bff185a2e7c6078053147216d45e080e1056e0b245c6808716ae1e5c378814b15160c0c24887931726159c56f86f30a22142c4c483d313320982070c053105e1da441683f7006e038400d804902520d6c35b847108e61dcc3b887b70472193424f87a501d60ca20a5c67704ba14b435d858e810f2e345e08769104a20bc01b8ab713420b7451381cf09ae125c47d8a7f042604a4443882d0db22ffc6168b9f181e222c05c812115160c0c2dc86f116862d2c14386330c0208344708837121a166410c8adf04561bcc0bb85110a16219c1e98a3681071e0c015c47f0056000c1d3405380361da441287e1105e00dc31d8049133e2adc4d082dd025a289c0e784d714ea125c47d8a7f042604a441683f709e21b645ff8c2d173e303c08f811d02322484029824d07a62e345e08083059204843cb83030de208f2041c7e10c76267c3b98771156e268416e8a27039e135c53a849711f6084c61686b708ba11c423982390c9a2d5c3cb849f0f4a020a024c0370ee61dc455b89a105ba04b451381cf09ae29d424b88fb14fe084c3db8129017a0d6c3b488250c7620bc416881900361f8427886d917fe30b45cf8c0f09a61c6c46a89a71782127c3d2847108e6120c263804916ae1e5c041814b01e203a407788d1103a119c35d8693010e0ccc333803b171a1bc447f88e1121a0864115817710ce30945708a1b12f61244181866d0ce2284a0a5c82f003600dc6168769105a2ffc4128129025a134c3b989a70ee21c6c24f87a5017a235423884730f6e1e740248b571342289c0e782dd09ae2adc53a8213092e23ec3cb808306b60fdc07080ea807711cc238860305b600ec0c8832703a6052a075c6c915da20d44f987810326062c0c785ab089611fa041c48317821dcc3b88ab713420b7451381cf09ae29d424b88fb14fe02f41ad863b07ee20643f084f10db22e7c08e811901060d6c1fb8545157a014c07880e911a2263435d85ad042d020e5c686f101d6020c3338835062a0c744f9815681d72ad402980f101d2234440e84670d761a4c2f1833303320c0c5a180ea80a7038425f4049806e04a400d80bd11aa11cc23887730e361e943b8849f1782269c3e484d3156e268416e812d144e073c26b8a75092e23ec53f821306b61da4412863b09e220bc41686d917fe30b45cf8c0f04be0714187895106062e3419e85b90de2012407880ef103a1a4c19988ff11c2243410c822b02ee219c6128ae1143625ec5a1863280931da4416801b104a13c43f080370c761dd4029830f171a268416e8a27039e135c53a849711f6084c53f83030b721bc43db879d17821dcc3b883f717fe30b45c6863b0fc213c45cf86c915da20d41a48b4313e609dc31982870f021e444bd88e1031e0122029c82f048a014c08e8411053a246c13f8157947a0dd209bc24501720c7a096c03f003504a646f89a105ba26d42bf809d09ae0bfc00d82390d922adc3b48825110e18ec01b882d0fc213c441786d917fe30b460787b709922f04096803700362f044d082dd136a15fc04e84d705fe08e43b48825110e20bc41688190db22ffc6168c0f11160c3c5c68129007e006a094ca2705960dcc47d825709aa120c5a185d714ea1bc42518ab11696180410688370b322b7c24c8a8b132a04a2096cb57007e289c165837311f6095c3cb87710ee6127c41a87af16862b2c53a84a3156201a45a5820d16be20dc5b6871f11d60df42d18618825322a41074057904e) (ReplayFast.packedGroup 6 0x2f419f800d044a00dc024826d04ca09ac12c825d115201cc01a84c90f2a235c32888130ff604f409d89c8809315144144047817a068405c82c3042100de1fb833f04be068443281b50dea00da01dc82507c6003201bc92f04b900d61fb8233067e03dc50e81850c9e2632004cab713420b7401a80ab09ae1ab447d8769104a089c51c800d104e1fe431d8887151620bc41686d917fe006c5c78829181e2f043b88773006e285427b87dd0fb60024187882880132d5c3cb86f1020630b40048c2d16ae1dd45a18acb00760fba004ca270b6a29d453f830309221eac5c9856715be1bcc5268a4f0c621b24282875d001220d42be85748077209c31d8829105a08cc36c8bff171e0fdc112839914ea0f2c53f834f06460b5a01bc0bd1052134c1088036806b003441387f90ed2209431d8241105220b4119882f0db22ffc00d80bd067e2e3c55b8c0f13420b742048c2d17821dd43b98035001a0f8c41240359042289c1fb811f039e29d426b82270d5a29fc47d83030b721bc401a8b5709221eac5c9803709ee06dc2e082e7155220dc5af8b43169500de3db87210d5e1e942638366806b20b41fb823304be0d7c3448745022d00be25e82a68037209400d8a8d104e00342bf89b5134200bc414882f08f200d41f1800c806b20843b4882d034e061a017cc2d0ed220b45ff83e31042289c5678a7501f62e3c55b89a1136a15fc04e82dd0cf223ec30582790b721bc45468827105220bc5e0830f16ae124416f8b930ace076c51c8131005e02a4289402f9032209c10280b480370bb4006c825012220ac46f8035151a2684006837b105e1da441688250036208401b802f14ea29fc54a8819156e0b7426b82ff1686092c33c88fb0bae209c103808b0f66116c05e835b0db22ffc6168b9f181e2f040708b8d0de200ec35984f100ce013201dc15f0a762d2c31982870c02083402986ff16ae2b7c122825f0392103c027802312b22b640dc8757019a0ccc14e811312f61004220877e806b0034410803f003500be00688df156e268416e837b09ae0bfc41080371686092c4da857f144a2b3c0ea837311f6175c00d8bc1115620bc3b4882d0db220945ff8c2d181e00fc4138a8d065a2d2c300868b041a0a1c470890d043208ac0bb8867184a2b8450d86ff028e28e431a8a750e590036006882f0ed220b401d8827006e012440481a7156e0b3c22d8a8d1032006c41287e109e21b645ff8c2d173e303c4d082dd06b6015c04588d5085a2b5410387e5147202ac53a812504d600bc0ce85ff171a01143058a7f04de0e0c29688fb152a1d943b3879707c20ccc3788ab111fe1244139400d806e20bc3b4882d0076209c0248809034e2adc5e082cf151a206400d88250fc213c436c8bff185a303c4d082dd136a15fc04e86790c1629d447d8087144e09e424c85b900ca00dc0248809156e00ec4d082dd136a15fc04e867911f6182c3b488250036209c167882f105a069c0438a2704f216e45468a75093202ec01b804910122adc01d89a105ba26d42bf809d0cf223ec4178827059e1da4412882d1032069c53a860b17822a341fb801b0fc213c436c8bff185a303c26987d10106134c41781a708b60fdc40c824504be0d5c22e82fb011227ec090800f006a011c006826305360ee423f4083865e2d5c3cb835306b2020c5138279093201a418281b103b62b7c51c8757023a081409885e50cbe1bf422181f5090600d451e8589134d02ee5e087e109e21b645ff8c2d181e097c31a830f096628e45c6842503b61bc45a68b430c020bcc377815280cb2d5c03483050362076c51c811d0262110c03280ba810f1edc3f084f10ba21acc2fe8087033a191c43c87a5025606aa043c5fb037e1b742fc826d09661502041c1c30bfa269a024c825012220bc3b4882d0076209c0d38ab708b62a3436c882517fe00dc616801b173e303c4d082dd0106015c0458207147202ac53a87b3008a182c53f88fb152a032c5ab80eb105e00ec4138083040e022c3d980cb0ed2209441684c9009200dc00d86b30ba21edc3b987e109e2070c04340eb8f2e289c2da800500d22f040708b8d09221c943c988e1172624342b38219045605dc4338c2515c2286c4bd8baf176226bc1d0874f07b9038615b85450af6263412c82db064d032e05c81c8810700dc3b48825156e00ec546882f105a1b645ff8c2d181e268416e89b50afe02745e086790c1623ec0418a2704f216e453a81090196020c51389a1136a00ec546882f006e1da44128a7502122adc16e857f013a19e447d860b04f216e45e0882d104e1b645ff8c2d181e222c31a830f14722e340ed86f1169a1804106883716861662065cb5700d20c145a180528107132401b87b700361da441280490ee600ec41387e109e220b441785d10d66070c0418087810e191c2f3408787ee160c2fd81bf0ee213543ce85f9106a121c40f88cb04da15042a4854b02420d3424085530a2600d420f81510505020e01d89a105ba2adc4da857f013a182c33c88fb006e2d0c2eb801b178220bc3b4882d104e2a3436c882517fe30b45cf8c0f0c6a0c3c51c86d5171a06cc378832d050e2d2c31988e10c0208344868219045605dc4338c2515c2286c4bd8baf17620e843a780af0e3a29d40bc4049803600dc5e084d3105e1da4416803b104e069c55b845b151a)))) (q (q (ReplayFast.packedGroup 6 0x21e43b1835906a608140ff860d12c6041c1df80f3004e187411a86a70df5012600183d28003209400085010ee2127a000c82b001211dc02e882f0012014c0078827104a20ac3b4882d02ba20a40cd87150fc213c43db875d09920244280806b009201cc01b8065104a20bc00788270ed220b403985010f6e1d742648009105602fc0608939131a1724000852b0df21352032c04b10f208140d5822d127e09b437b86f90f4a22bc17b81bf0d761ae435882d102e212e43944037905e01cc1fb836d08aa02340d2804b10f200dc10281ff045a041c44683c3078a258c520806480bb208441285010386135202acb4312ed012e10586c510f1012610a814c80571acc2a44011801e2a3441380530afe26d44d08821144a1aa4070400f90561dd4417800908a611dc01582c1067e00443b4882d0d3a003c1358046805720ac3b48825001220bc416802b0092014c3648269094220a427887e104721f4c163811b0ee213243db80df093e059424a86d306ca11a43d2834d0ae612c42314049905a1024417402b80a620a4412802b02c61fe4282804b04be1b24004847709e21f8431d87d3058e03ec1ab81670da604143a08a2c8057012c12f80090ed2209423b882909e21f8431d882f105a0db43e98453058e03ec1ab881908ba088c15d86d3018224e41a68a2d095e2004212831b0ea6012441083f700aa0394074802a80971da4412805301222adc364800908ee20a43f0863b105e20b41b686d917fe08e45c689a105ba15fc4da809d09ae303c5ab82ed09921edc5cf8bc108a60b1c40c8a75092e01a447d803f1042289c02e8587147205940338b430f4a12444bb80ad11c22434068826b0aba10d421c80b90a460cbc3b1835906a618741eb804b017902e6607882f0ed220b436c805310522f045ff82ed173e2e344d0857f136a027416e84d7104a002453a849701222adc03488fb007e289c2c38067092202b4470890d16ae18ec410805d168625dc11c87b702ca1e9451c82c70d9211dc27887e1110e1f4c10d80b902da2b7c4c482ad02022a2c0d3832e81a3303c4178769105a1b64029882917822ffc1768b9f171a26842bf89b5013a0b7426b8825001229d424b8091156e01a447d803f144e161c0338491015a23844868b570c76208402e8b4312ee08e43db81650f4a28e416384c908ee13c43f087d305ca02e40b689a313120b3421083010d9215cc0808346817b05b405cc0b117461c2c50d8ae1019602e410180bd184603444d4405d905e20b440c8009058e114c412809108ee0db408e80e3127217cc197876306b20d4c02e826d04d618742ae824714820f0c3be405d801211dc163882f105a206449c832f06a60d641fb8829104a13c41b687d3008e12cc1a1880100ba258c1f885cf08560ec2082c9610902168c34740498d6601241284103817202f410141018d96164424e40fb8012148c415825f057503ae56e894c81c32d0c34180b081af0af450d402f896e00ba046c40d04120232066cc270375032e61281ba81872d3430040bd985a1ad205dcc2d043102e6616886a816b080439240ad8de21c92055c3a911fd02a610088fe814f080448040958f120dca023c0471055015602a882a810720ac1a280ac802b2364415401180220052039c197115101ae3af86e680d323ec109879680cf29d44d08a27039e29fc4108299104901964eb83a480af049c1f6405380f20022026c0c3015e1e5411d86648097293452782d51029002641280090121012631d86930a1d002646f8008801b14043d2800c808f206436840379056097c19e81fc801320ac0048824803f1f8431d8094801b2bdc372801a8013003400483e3104100260068501001100761fc8726801300dc00680090e2a1f8400e87b709aa06142418771093e1dcc3d284f10ed2285c413801f0eea20b41fb882f106a2bdc4f9824708b60d6c04581210e2e0b243988613060e1c9c516806b007708d42464037801a14043b4882f0eea04bc004800d142e209c00e87730ee220b43d284d5093e1edc0c2848304660cfc1fb883515ee27cc1238281057e204c039825c806b09ac289401f803a2d5c3b4882d07ee00240068a17151a209c3b9882f0db22ffc43a8ab7181e268416e89b50afe14043ae809d0f4a2f0433c860b11f61e5c3db84c90c3a2b4412386e10dca20d424f84690036118c4f982770906289c5a184f504f22b2c5a5821500d2035c0fd8775003e1f8438a847904d2049c2228577046a188c2de85370e5e15c200fcc2d0f1e2e4c5c6833f04660afc140825d00e60f3a00ec82f001a00743b48009142e1c543f0882d09e2209c02380b9040e097c045881902420b2408a87b3145a0faa00ecab713420b74004800d142e15fc4da809d0c1619e447d8b430bae1c543b98771106a140424f84d517821da4416882f07d230b412f888b07ee2a3436c8bff0fc221d43d285e713e609dc513826304f22d2c30083a9006a222c55b89a105ba15fc4da809d0c1619e447d8b430bae0ea45138769105a20bc1f48c2d04be2a3441386d917fe00340048875181e08140808411023a012c53a80a703820ab400f8adf006e16645c6801c806b28e454b857f001a303c4d08b8d003a16640a381f10b6d0026004882a8037140414540098eea1da4416803b10420fdc414882f0f6e006c00482070466) (q (ReplayFast.packedGroup 6 0x20b45ff86d9006500564108083002a20ac16387750fa6001e41580b3108218ec36481ad000d020e00a882f104220ac059882703360b1c4208775035a1da44a4882d103202f419780830ec60d641a9809701e61872012c15d0ed220b200ac82f003220ac05988210ba21edc13d8345002a00943b4882d0db22ffc5cf863b0c0e02945a18c0f16ae28e451284ab0b9a142436484c915da188409a8bc1081609b436e81ad0f4617ac2f78ab7017620ac1a280b3081609ac13680190ba21b2411684c9105e20b440c863b0f6e265406186711292024c41487e1130619a426984ef0d560cba05dc59d11f61e5c56580bb0032132436487b7105602cc1588627017e24fa05dc829171a1e4420388e1121a02ec101817701962b8450d897b05a61c3c47586bd0f8500962e887b7105602cc50b8829056e21043ae86dd0f3e1e8c41580b3142e20a415b88410c7600643db81650d9213240358319127e16c41cf81c70ad50056410801904f602944158345181e20bc51284ab0b9a02cc51c8827008a005441580b3104217443db83450ed220b4413840b04da096457b81ad07b2252439d8739004a20a43f089830c8a003200acb9f0ed220b45ff86d91782102c12c826b035a252455b88fb0f2e024c07489b50116081c3d9801481d32e344108b4316ae289425585cd1472011447d8acb151a209c17c80b50cae02a40568a1b0b3600ce570803281271edc41685d110560d14059840b04da0f6401282b10c39009641583450166102c417882d1032174c15b87e500de0b841ac8353004a025c04980f3087e0e5a01cc039056a0a02072c643101225d44a140bf89921b2431d869505de03b427c87c30a361fd405f40e3883e120206dc0ed04aa197206cc82f01f203641dd80db028103864d7867d07a5037e078810c81bb2b2c5c68b9f147200a424d82a501af07744bb80ad0162033202acb9f10522e3c1888a75080e0154470849101a3035c0074029973e011447d8acb05a602b401480cd91c2286c0074029973e25ec38589af07422e8c06e8028801f20bc60786d9001d031636482490b46196c235860e81871b2433f865a8183022428c40bf8fe20e7a05ec35107e611b40fb40b98c3e0ae205aca8d104e28e44108a25013a0be42d940b1973e2e34414897b0e1608c436d40ab8c360d940ac84ce81532e343198977171a20a44bd870b0f521e42053c6c9051d000e2e887b1000502762098a391042289445582f9094d023625585a914ea257a043c63b03ba1c7c554896109ba08fc1d1855680432894255882109220b4c55880210e3e053c4af406596ae16cc4bb806480cf23e42eb80210e3e03140ec4065802217a4010871f0739015e47d805680bb00442f4815515bd015e24882f502e9002e284800a80ab1c1c3404053851210ba023c1a3035d010e05480ab12ee0abc15985c5156100de415826b143d00ae35280b080530a342f44027814e29a405a40018ede0002007cae10e9a003a008cb5702b5003e05d80cb0805002639f87a10176080c0bb80cb019a1b6460689a8800716944588502800320ac0078827001220bc000815d0ed220b2000c8251056000c41081c3000220bc41480270ed220b440c87710bfa0042013c0010012003c4178379104e11540cd82c7086609a43f084f10fa6128401382350d4e1da44168047072603fc14b40278aee1da4416401194d604e2001c82b104a20a400487d3105e0004250837900ae010c11a87e109e21a9c134800f104e102c0d3876910590006000800f104e0024417882b02ba1da44164001904a20ac41487e10ed220b45ff8b8d00022e7c00789a100a615fc4da809d05ba000c2ee8ab70c16135c4df88fb0ba2289c41082790b72002423b8827033620bc1b682c70222178458685970872069c43c8209140204cc51c8a8d14ea0ab40ed80c305a602b41d8804b0db220a427888cd08aa303c264810f17820cbc4708357121a2d5c02a85e917461c2c50d8ae10196040c61189a913a60ccc17586128007002400184771055000e4128009001e209c029819b00022e7c4d082dd0afe26d404e84d7137e2a34607882f01222adc47d860b09921edc41582c70ed220b45ff86d906da165c40c815d14ea1fb44148b8d12be13c43e98bc1004e208451288ab0d66161c3408b430b7218cc2ac80ad11c2243401b876306ae2d5c3968a1b15c2032c0818c2313521f5446284ad116a000c4108523127200ac008400380520d3437d86dd0d9618741fe85eb0842091c2a681ab079209c40f0847f02b2000a01bc027104220bc004800f104e20944158769105a057441488190336165c1b682c7065e148c49c803704be12d428a86d307120e2c14a834d01d500de0298825004e20844178009001e209c000882b0ed220b40ae8829058e0cbc291802b103224e460786d917fe2f045c68b9f134215fc4da809d05ba024455b860b09ae26fc47d8a8d14ea257c512858711561a042dc8b430c6602b4470890d0ab2066c2cb87ed16ae1cb450d8ae10196040c61189a90faa0042001c003137500a60f681d0802329d40078a8d00a6289415688210d6613c4004882f0b0622d43c8802913a628e40088ba2804f20bc004800f104e2094000882b0ed220b40ae88290fa613c40cd85970fda10e41b682c70f6e13240488455034e00dc0258087065e) (ReplayFast.packedGroup 6 0x20a41888b9f171e2d0c415800308ee029400c8a391042289425585cd0a12002c53a849711f6175c20382b70ba60d1403b85d1115611e416780b316ae1edc565876917fe00545e0805511c20be400789b5143618b435982bd0eea1b7416983fd010d00563b48bff1472142424b8b8f10522d0c4138a8d12be2f0402b8014804320bc22d8024802b238406840119056004441480b3027d004641087730019002e3b4882c8007000c41580b3021500261a2803d04be2ba2003ca7503d1000e4158007058e1adc00c800b104e000c41580b310821edc0b280090ec60cba004c5dd0f6e0022005c0071056006400180b3108217743db8345006e1adc197870d0ec61224004c0090c3a10642944003905602cc003800303e6004400585e106dd002e00c800b0992209c364863b000e1edc41580b310821f2c3e1893f0ec60cba008c43100a5002e41580b3000e000c0cd898b0aa21c32003c00702d6001c31d80190f6e000c0f9882b016600f400588290fc213c401080110ba217842ef85db06ea04340f289a701e2260c40e88d10d2619bc063853f0c2d00463db800700160044010827b1056000c1a280b3105213c43f080150c761b7420586ed04d6141c2fd805880431da44164011800607cc415803d0166002c41484f10fc2001c31d80190f6e1b240b2802107ee00442e885e10bbe1bf41ba8143134e03c44c1881d11a21a4c33780510a7e1092010c7691059004600380190d9209ec26487b702ca000c4158345016620a43f080150dba2bb42fa8059081609ac283832f0ec618741eb893e80170044313800a80231da4416400b800600f41fb882b068a08cc0598015000e18ec00c87b703e61324158861d0e06107407b800b0ba21784496808f021a027c062805f01e214cc0df899a8017132436487b70442203a003c007104e20ac059834504b2102a004c6c515dd001e0088007105602cc00c892d104e1edc001804b0f0e041c00482070a5e1dbc417400990560d14059801500321edc20581ad04d625d402c85070131001e00c80031056209c56a89b508262adc324860b1472011447d87970f6e02cc49681f303ce06ac0038015049e1b742fa8a2705f2082c2648365131615442838b9f00222a345ab8b4304522b2c25d806f0e2e2e3453a84a90cae257c056800512ee02a40058805100e2f04197862b14361d8c4a585270c3a24fc110841d04aa0bbc4f8805d1746274c0048bff0c7e1ddc21b87d10675002e3db84170ede2ffc2cd80331782286a003c091105602cc00888270006093c2a88ad5003220ac0598003125a1edc264804b06ca001c1fb803d068a2bb43ae802113161edc264892d00960d94005402190521f8438a84f11306008400e85bd04da08d446b82810d421b7407784148043171c399821e80231da4416400b80961d7426487b70b8221040a6893e800f1edc322864702921e9414840038006208400380190ba2029a001c0191042001c001882f104e002c0cd8821000e186c2e8882b01660b1c03d87b7002a06ac302855f105a0db405e801102de0cbc07f876306b20d4c0d6861d129203ca008c82b01660d14205400b905602cc085882b068a209c410800700321744059840b04b2002c3db8a6080172524417800b0042209c41583450166102c12c80191042174400387b7009a2e7c5e080150dba1e8c3cf87690c3606ac0528b43144a12ac2e68a39008a2a34011886115da024c36686bf171a138c008404d905602cc00c88210ba2001c30d88270f6e06ac30280150fc21634529804d003220842e8856f0f6e1b743d1879f0c36209c0d5845b15ee01ac576875d09921d2c05586bf0e621cec39e86e50e060da416281590b421a6c1de852f043a1144375404d83c213b422384d4804320ac059893a80232ffc5ab8ab711f629d43cb8acb0042101c050400b8032208451284ab0b9a28e40228a8d000e008c00585d1115620ac4148b8f009a0c440e389b50f6e0be453081d9156e29d412b8797016a1bcc2488adf0e92004413a882b105201345ab8311056e0d045c78007091e2d0c2e98077156a0f5447183090a4e01944158269012d01963b48032800f001c41580b3021501361ab80b30b1500e60e081df009900963ba89fc802b09b403240078ede00544178821007220ac1638769105a0db43e98006802b00e400a882f00321edc41085d1105602cc413819b03c60b1c420802510521f84041807902de0cbc0cf87630d9e132407880db127d020e41582c715c500964178025105500e6410803901060234410808310560d1401c80d3105600643db85d101660adc42086dd0c761b2426482b115da24fc12a85ef0bd603b4401408d90521f844158019068a18ec3db85d101661b24264813515da1884205826d0dba1e8c2f785eb113611bc49f86970891020e41580b3127501963fe840a807320844178015104e006413d80bb04da20ac135826504b21edc2e88769105a1b741fe806510560d1400c87b70ba202cc15b806f0b16174c17088890ec61b2c01c89d101ce13240eb893f0d4202fa032cb8d10522ffc5e080a51686289425585cd1472011454688ab016606b40eb8ab70a8602342a788fb00ae26d453a87910f2e1d2417c806511c20b6404140bf8916028a05dc82b068a02cc2054097905602cc1a0840a8107286c019cc0f105e))) (q (ReplayFast.packedGroup 6 0x1354261800f00e201f429c8535019202044a7806d0416170a007c03d068a097c14283f7104e07cc23984710012003c077844f03120502007c8270b7e03e404f81cd008d001e413800b10561dcc002825f001a0d1401e84f10fc220bc1fd833107ee0a1400e88c1046a2a3c122835708b61dd43b8861300120c8404286b3005e14f420785c700361e2c00b4005801a002c41780051056000c31d80190f6e07cc059803d09e21f8423c82cf0d92132407e81650ed220b411483f7001e20ac00c800308ee11e43db81650ed220b426486c90c7613c43f08023000e1b2433f8677045a19842f080de800f260c3b8871b0f4a127c50986dd15da0d943388461000d003e00a84d30e361c644d387a5093e120c36e80330eea2bb41b2846100b2003c23387c3000e24fc34886970eb620ec23288d101e204340a081d3087a167a00ac01900060b3c41584770ed220b4114863b09e21f843eb8775002a132436487b70ba2196c576866f0be217b43344015801e177c326400f905a01641fb86c9007a07cc0598aed045a19bc33080f10b1e04342a684cb0ffe141c23381d30c79001e331866108ca06040be8380800b003c413800d1056002c3f0882f003e005400285e10bbe176c08689a701e2001c2438a53011e14fc11b40078bbe1352002c00b000e1c6c3b98004800f20ac417800d104e007c00a83f70452003c0f9800b0fc21dcc00284870c8e010412e88c10b1e08dc078807e800b20ac001847700320b3c23c800b0ed22ffc010882f001a209c00f801500e608a422d800f144e1edc5a18a3909aa1e942418121132a141c003808914ea2f0400288270f6e18a45228107048e159430e4005936a00e45468b571472104c17c804512be01a447d800501ba142c0134021801620ac38a8773105e0034413801f002a0fdc264845b001e1edc01e81f30fc20d1405987750022121c164819901aa2b4426a87a514aa091c39880d9007616f200fc76910590046415822904ba120c2d3400f801a07cc005882f1056000c23c80b30032132400780110c86191400f4011800620ac23c87b70ba213c43f087730e361e942fd86dc801f20bc005800d00321324415882700060b3c23c87b70ed220b400a85d1055607cc059803d09e21f843b980e5003e1dc400789b50d6600dc2f388350f3a205c26f826d0ac2158c00e80b9021e038a007c00b000620ac00c82cf08f211dc417800d01ca2adc413801117822e7c3b4882d002a2e345ff8a8d16ae02945a18a390826011447d85d7001e00640728ab71472104c0228a8d104e015c53a895e801f02b4470800f143625ec3858baf176226bc1d08ba30ea61d3c0578aa90bd225dc5588a7512bd00560378014802300642648003059e20ac23b82ab03e602cc01e84f10fc211e438a80110ee6039400f87d70e761cd457b826d0039007e3db8769105a1744413819d0c8e00d43d284830dba00cc09085f5041603040ac81ea801b2084005803f001a20bc00f882b04be2e7c00c8a39144a12ac41088ab0b52000c23b80a5068a2d0c23c82cf104e01141fd843b00422e345e080e5156e23ec2eb8025104e116c122802d024500964da80b50c6602b4014882f08b6009407040298ed225ec5ff80cc803f208400580430016208400c8023003e26d401485fd006d00a64158003104220bc0058023059e11e43db8769105a206400f89b5040e022c3d9802906b6116c26485d10fc20d143b8879d0ee609b437c87a50da6269c45784e90a0e264c01586b3102e15a440f84f30ac61204350841f0e02106c3934043904e08e42f34039956e1e1c0838144806f17440e1803509921edc4d3878b0bce205c40f85610ac624fa01ac64709a9009e5ab8acb171a2e7c4bb8491004e23840078a1b12f60124058402b8ece2312014c06f131a02da011c0190992000c415847908ee1edc2e887e10c761b240b280c30cb618444c186710e361e9436e85ef0bd6210a00fc019147228942558821115616a428482f9012a20ac0068003059e11e423b8769105a2ffc5ab80a51686019c5e0801f10422f0401180e5156d008e00683111056000c23b882116862d5c00c8a39144a0be425588ab0b52142404a81d915962a3404e80a500ce0b3c23c876917fe20b45cf847308e2010c470800f143629d4396401f803e024455b401f971a2a3404e8a39144a0be42558821115616a4284809503b22e7c5a180b5005207e406b400d905620bc005800d0046206400182cf08ee007c413845b04be0d14015820701161ecc016850707d500ae006882f0016000c167882b08ee007c41380230876097c1ab80b3068a0cdc1748039178211e4410801900422e345a180a51472289425588ab0b5201140728ab711f6175c43a89b5016a18cc3a482f9151a1da45ff88e1001e286c16c802b15be29d4379402d904e081c1ab825f068a02cc016804f1326074c067829f013619ea010c82f037a00842df80a280471da4416400d90421dcc006400b803213243db882910560adc005803d03e60d14417800308f202cc01186c90ed220b42ca82330ff61c8c019804100ea0b8c064803500b5008e414882b001620bc413806f002a008a01ac775025d00ce2e8812b0c21008e3b4882c802b00d409040118ba600f415587eb0ee21dcc00d400b8016024455b400b8022002c18788288017) (q (ReplayFast.packedGroup 3 0x285c31d8769105a09141ab899f06620fdc00e801110560034002825f01660d14005800f000e1da4416803d050a10ec3f0863b105e267c122877500121e541db888d052603d4018850712a1004619082fd00c60184064400f89a62542003c82b000a097c006800b0fc2001c2e885e10bbe003c19883f7021a230407882370a7e294c26a400f8ed220b2003c007104e20ac002825f001a00f40f9800b068a20bc00883f7050a23040078013048a116c2c78031071e0e1c14983c080231da4416400f83e620ac1a280b3007a13c4198800304be0fdc4608235151e0a1415082a30fc20074413847308e21d1c00884870332) (ReplayFast.packedGroup 1 0x41280010ede20bc415800308ee02cc1a2800b0fc200340f9803d09e2001412f800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808080400900000008000a000000000000000008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808080400900000008000a000000000000000008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080400900000008000a000000000000000008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 157, 159, 175, 204, 207, 218, 227, 235, 243] 0x808080400900000008000a000000000000000008020000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
