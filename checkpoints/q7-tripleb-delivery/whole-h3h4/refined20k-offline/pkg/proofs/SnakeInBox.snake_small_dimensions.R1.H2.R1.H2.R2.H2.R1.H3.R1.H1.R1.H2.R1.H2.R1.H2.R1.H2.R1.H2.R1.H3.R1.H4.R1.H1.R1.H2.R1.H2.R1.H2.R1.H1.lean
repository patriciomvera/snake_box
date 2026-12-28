import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcf597242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe75c7250)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf5de4258)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfcdf225c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb824c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c436869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469853)) (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12581a)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbc5712e0)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622bc568ab)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c1380)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xff5f73ec)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd159b244)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12689c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6a054)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a839) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd85a9248)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb956b236)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c4e89b)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfe5f525e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744681d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1161f7)) (.fork (leaf 0x16625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023fc4087f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11f88e)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d80a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf3de0258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5250)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x130830)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be344678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x122894)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e234467851)) (.fork (leaf 0xe619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a869) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124898)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8569236)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x116a2b)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f82e)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1422744a81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x123896)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4561234)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35469855)) (.fork (leaf 0xee1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe05b924c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1942682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x5)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12c828)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1288a0)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121812)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xffdf83ee)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021842f821) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c336)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3182b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdf5b724c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61ac33863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba56d236)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4888f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfedf63ea)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6565234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e638c698b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12781e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635469853)) (.fork (leaf 0xda1a432845) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x20220438841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf4de2258)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be36c678cb)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xce595242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1121cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a472869)) (.fork (leaf 0x106a0b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x124818)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba3544e895)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfcdf23e2)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11a804)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0xd219c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb836e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c434851) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12e8ac)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x133836))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12589a)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128820)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf825e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842f851) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdedb624c)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd8daa248)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb9d6c236)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec4f89b)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf625e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb5d64234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235462895)) (.fork (leaf 0xd219c23827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2b44e88d)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc59873)) (.fork (leaf 0x13623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfbdf025c)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x16e27c4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe65c5388)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3a472865)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd0d9a244)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a859) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be35c4f897)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe35bf24e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12f8ae)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd45a1246)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x112a23)) (.fork (leaf 0x16625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11f80e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d432863) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x2022043f841) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb024a)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1da1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1005f93f0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021842c851) (leaf 0x131832))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b736c)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x79072)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021f43a83d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd9dac248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbbd702de)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c124e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xff5f725e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x13a2544681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12789e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc758723e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220430841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46411e435994621cd21abc35906ae08e21d5c42111e6272a1d3c3dd13790e8e40d89c684432724430822110c90e86176839586960d1c11c4387864a0cac11e43859c8e395a15dc2bb19550e0e15d8ca886ff0aec653437d857632921bdc2bb19450a6614c8bc086ef0a645df436785322ef21b2c29917750d8e14c8bb8854b0a945d94361854a2ec21a6c2a5175d0ce61528bac866f0a945d542a985522e5219ac2a917250cc61548b90865f0aa45c7431785522e3218ac00b17090c3e15c8b2c861b0ae459542fb85722ca217cc2b9164d0bde0aa8b0a85630ac457d42f585622be215ac2b515d90afe15a8aea854f2b7415f82a7159d0bce15f8aca82db26e40b6405d93720172169c2d30fae272a178c97f0b621cd2177c835107a0fec1e242ed87ae0f1a175c9c30dde298437642e98bfe26b43c742df86a608e216cc9c7097e0b5e172831885ab196432d89da80a7014c02780510c761ee44e1406f80de08e2087c10f137d0aee64f8001194104460db89c2805726fc085802b0221011e185804706250ade4e086d514b61b4a157cb03160a02362d9808d13910ab62e489c485532e241378b8a854b2e9c5d4816982d21a444e2416982d2270a151cb97142a2e620cecbc3178a06460c8819d13821abc4e14299976a0a045db410196ea2dcc5a38a11169103de5ae80f716bd002e0058b6f16ba2d7c14b800b05560ae45b78101163a2cb459f800b057205545b7810116e22d545ab8b4716922cec59582d516350a5e5988a0f166504065af8b5d162627fc58a400b85ae040415c8b2f05562c8415b8b1105622c041518299054a0aa41568297001639547298a908017002c54f4297852e2ab2156c2ad156d0aa61548ac4854b0a9456a429985322b92151c2af15e5040615c82ab02aa0ac415a8b43168a2cc45998b2d163a2c7c5898b15161a2bec5768101054e0a8c5668acf15922af40ab8aba82032b7456b8ad902020aea16bc2b9055605545ac8b5b168e2d241608b3f165a2c7c16acb0b160627dc58242c196922d1c5988a0916650afe15f8ab904b22aea15fc2a315790aee31b89be85732c8c13f8b248557055415b8b0e82ab0ae415d82ab054e0a8c56f8ae115b22b345678ac9157a055455d42bb856a2bba15cc2b115f90ade15b82b5055e2bc215bc2b115fd0ad6573800315d10ac657a825b15ed0abe14c82ab15c50a66152829915a50a9615482a515850aa615682a915690ab615682af1ca6394454742af80162a72156c29715550aae14c82a715a10a66152829915810a9615482a515650aa615482ab1ca2393c54642ab80162a6a154c29715510a9e14c82a3157d0a66152829915610a9615282a71c9e393454542a780162a62152c297154d0a8e14c8aaf05460a947258e49150d0a960058a9485470a5c551429985320a8c7268e4b15110a8e0058a9685332a9414bc9b91541002e4da8a928013002452c800a852b002452b800a8527002452a800a85230024529800a85170024525800a800f002451a800a800b00144f58006850300144f4800684ff00144f38006800700144f28006800300044f1800284df00044f0800284b700044ef800284b300044ee8002847f26ec4db89d6847b26e44da89d4847726dc4dd89d2847326d44dc89d0846f26bc00542359342002a119c99d001508c649d800a845f23ac005422d91d2002a115c8e7001508a63fd8006844f1fe400342258fee001a111c7f5000d08863f98006843f1fc400342118fde001a107c7ed000d08363f5800684171fa400342098f96000a103c7c9000508163e2800284071f0400542018d4a001a0ffc6a3000d07f6350800683f71a7c00341f78d3a001a0f3c69b000d079634c800683c71a5c00341e18d2a001a0ebc66b00050756334800283a7199c00141d18bba001a0e0c5db000d06ce2ec8006834f175c00341a58baa001a0c2c5d3000d060e2e880068303173c003417f8b9a001a0bec5cb000d05ee2cd800282f3165c00141778b2a000a0bac591000d05ce2c7800682e31634003416b8b16001a0b3c589000d05962c3800682c31614003415f8b06001a0aec581000d056e2bf800682af156c00141558ab2000a0a7c0070aae00120a0c0070aaa001209fc0070aa6001209ec0070aa2001209dc0070a9e001209cc0070a9a0012098c0030a960002097c0030a920002095c0030a8e0002091c0030a8a0002090c0030a860002086c0030a820002082c533001103fe295800881f314a400440e789a20022072c2fb000902ee17c800481730bd400240b785e6001205ac2ef000902ce175800481630ba400240af85760002056c2af001102ae156800881530aac00440a785520022052c1830009028e0bf8004813f05f4002409d82f6001204cc1790009025e0bb8004812705d4002407582e60012039c171000901c60a0800080df04fc000406d82760002035c139000101a6059800480cf02bc002406581560012031c0a7000901860368004808f01ac002404180d2001201fc067000900ae0318004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbee17d8b6689e313c470e466789e2386a32fc2fb16d10abe1578b068c27184c58b465b8dce270a31bc0dd03b618da32cc219142e0872196cd0f065a344231bc25b069606e231acc490eca312a319cd5f11163582318cc490ece312a317c705039e08fc316c0050479182664282a1190515ee44a89da8abb1d5c4e244e1878a281c1e743b585ca11aa1cbc3fd09c50c7602b857b137d0c564e6842b061b130424742f79392108c4e4833f07ae0dca160c0d904e106f60de89c28573058c4e287b113850aae19f83ca8553272c16784ff08890a964de80f113da03b2151c9c50b8e116a150c2a1138a1eec4df41eb84fa099a0f4c1eb03d208e214cc5c70c75055627089ce82a7063c1334151876a222c4e44115863a271a087c2590ab903de0a88153138103d64df810f13fa0452071c39b072e2762005c2a30c5a0a6415282b1174a0aa418682f70016055415582b9170a2dcc5c38b31058203d45998b3116ea2dcc5818b0501c618244de40f596162c7c07b8b3316622dd45b98b13162a03d431889be81ef2cb458d8b2b16822d5407b8b6a85ef0bdc59d831502022d42186c31502020c345aa8b6d00162e1a316c19d179d0a8e5f18be10c5a2f441518bd28c5b0ac45d0836106ee0cd60ce8bcc85630cd431682fb16da0ac41868b568c5b2e0c17d8b6716ba2d7c5c08b7514262dca17dc2b116a62d4416082b5854e2cda158c2a705ee2cf2153c2fb0c5a18bc15882b50c560a9a317c2af161118b63098b188c5718b431589bf15ae15ec56c462d938e18b431589bf15b215e456b462d93862b6402d8ad68c572b5c02b8ad88c5332440038c928c47332c0028ccc8a1314244df8d910812363a284cd8f080e364225bc4b70a12272c6f7892d1be112de4e08def096e37c2284cdef095237c2278c4f11c3213d470b44f19396142470c84f11c2d142628489ce8c3f38dc14a8e38861f38fc0048e40861b0bdc5a0830f0c260aac58e42f7861a187c15782f68c3f184c58d42af96060abc4de808b1609187665f82e71979093e624824f1895184e58980a1162918465b98b750cca198411f45f59a12347468f8d0f1a22340c5208cf88373020403b41b7939e25ac4b68849098d01d64e181b700ea06e22f0c23f04fe08f22eec9cf12f61c544b545db8faa21a22ecc5630dad175e00082c5057917562d587348aa326f41ef83d70aa2100a2e9c9cb044e087c48845d18bc615842ae45cf937e16442e6c5e10bc608ea2e5c9c5137e16ec31e81b30eb117266e9847b1ba905d64e186e903c205d411f45b9939216d453f88668383272c4898a791229060e4df8183038218f22dac85f139107864e1855903c21ba22d9c33d066608f22d7c9c30f721a3c2ac45a19abe35841cf889d13910b7e1a782de8b3f273425f849889e313c42cdc4f51395137626e89ce8b331ed431d4049938e0e1c11e80490635165e36889c08b2b271c202804f063113d64be84f5139d16464df863f02fe163e325823e8b1b0ec401b80ea88e303641e44237893e12ac4ec40598c5626f202bc05900ae270a115c47108e608f2101c22b040608dc4ed458b818a032411c4589886a10cc11c458792f216022c2c9c910ca29e4433417f937e18fc0bf863a8b07024c05284668b0321844e4457f921e272a2bec7990f3a26f41f3808901d1156e44c889f047d085e10b89f3043512a625489cc8ab31b944e1405980b215f44e343ab875612422abc7090e1a276a18fc84b063d142670b8e190a1226044e4454b897e152a2aac88f111a08fa2a9c4ff06d915462d689c88a9f2ffc60a454d91b623022a5c2e50645152652f86448227044c4df4547939a109c2a2c4bf0a71075643489c882f305e40ea823a8a8727342138541898214e2267c98d099d10862cf84a0837f270c0df8a1b084114fe358853d8cfa19d229dc9cd091e2934249451f939a12fc28f4539891e273229bce03052238121cfcd5f073e3582299c96714ee25b2156c3c9148a0f12050c0a1055a26fa297cd331a8d14b66cd828b1b39149671185248a57236c294c3510789149e21384d889af135c716452589ae38aa288c5111391101e4718407138d13862708a2d09b114861348a2b04c9147e209848e83cf270436881e70d9d146e471857709a514662f0859c8a2f106c4e5451389e61372288c36f14720dc2285c6f30dee276a23acdd308ea3752284ce170a023862274c933091d139640f8a611039135e71382931c51134e26989be89a326fc2bb84d089ab1cbc396823a89a718ec534863c89a326fc3da85e50c75133e4c889da898f1cac394823a896712cc4de44c5948e0f1a0dfc1bf138512d63728a710dcd12ce3128a690c4512b6114823e87eb0fd44e444a190961cac2f6859c893b119c51f8468891b1afc36382ea863f212411d431b938e0c7c51e831a863f0c7c4e3448b8e4e273a243c2930a59054e0a986891395117e4e58445089a027c238823c88bb130426186e488b727144c9875688b309bc38f867b0ce9114e4bf896488a326f413c807d01d9109613c81dd04d5108e1ce8399047910860dc89c2881f1e7c3d289da881b273c4b58a8312cd102e4de808904f203b2201c62913790fc644283f08803231446189da87fb0d6c1ae823887eb088443283f1911208fa1dec62d13790eee4e186e9084e130c24c43b1822e) (ReplayFast.packedGroup 6 0xbd419c837b1969178630e8cea85eb170c17a872f18f5170e2c6871f18c9163629f871d18a114fe29b870d187514de29b862b184914de1b1861f182d0d8e19b836318010cde0ce833717d9067618b819d17b10cf600e801b137a03042c6402d84b2013c0164333867a208441383330bc1148e37f81cd0c5d146642385a504b61c842e185188843096c2db842089e309bc478872d0a7d05be291816e854f0a9c3a542bf854e2d8c15f861316f50c5e15383170a6e2d9225bc4b709e1168e2d184f08e8b12dc3a247ab8b461d123d2cdd11bc11e7e6e78de08f3b37446ef479b9b9e377a3c8cdb11b851e166d88dc08f0735fc1c1477f9aba35c23bdcd5b1ae11de66ae8d6e8eeb356c6b747739a6635223b8cd0b1a411dbe6868d208ecf342c69147659a1a348a3adc36719e90aee63782ba8eb331c415d4757988a316a3aacc4718b91d4e60e8c2e8017002c60647518016302a3a5cb63062d0a9e3a582a716711d2e59a8b4e861f38c418743779c5e0c3a1b0ce311c690cd67178e348187030c5fa42f381862fca005c0c300162fda158c2f317b5030e3a5833506ee0d8406182b117451d2e1798bde8e930bcc5ee430f9c660c3a26bce2509ad13c670a84f08e8b384c27846679c22199a3a1ce0f0ccd12de6f684b68b4737ac25b45a19bd2168a296cde70b410e0e6c6838286ff362c1bf45099b1214b42848d948a5b14b46d047419a9a1cf669c87379a521cce689873199fa18a630e8ce686cf32ec1b3436599720d921a6ccb70699188e65983388c3b0dec31486231962187466046238c46333a314ccd919b50aee64082ba865f31fc19742f998fa0be2304cc7905e90dee397837b0c5231dc3048c868c5318a464a472f98c21c7e626871d986e1c36610862b9826187e5fe836397d20cde0ce8bd4862f2de415f419d8c2606741b1833717362ddc18b419d833a2f1a309cb610a6f2cd45a542af95920aba1c2cac7055d0c3e1c2830f0c3e38f2187c30f1c890e161c285370c3e38ea29bc30f1c8512de29b8e01096e37da29bc5371c15168e2d18dff096e37d22d1c5371c1116862d08dfd096e37ca2d0c5371c0d0e0e1c185091b310e0e2968da486ff0dfc2848d9686ff14b46d1437d86fa14246c9437d8a5a367a1b3c36706fa1874664437d8c46335a1b3ccd919c50d961b283670c3a331a1b3c62319a90d9666c8ce0869b0d341b2861d19890d963118cd2869b336466f433986720d3430e8cc2869b188c668433999b2337215dc2bb0672182464743398c523272197c383065e1824646432f8c52326a17cc37f05f2182464542f98c52326217ac37d05ea182464442f58c52325a179c2f306ce030c5cf834c85e706745e542bf857e0d9419c832f17390afe0ce8bc8855f0be430982af05ea0afc179862a8acb159401d89bc892737e42618dfa881336141ef8d82880f101c20489be80df27342498499034601ba2bdcd5f1ac216842bd41eb831e07aa2cec25b0b4616722edc9c91122176a384c35507f60f1203bc25b00fa01da2ecc9c10dea17622e8c2590ba114f6137853c857b0004162841705791c0e12d807f068a01da295c4070a551c0612d85188a37146c4df44a184b6128237ec9cf12f623bc4b2448f891e273237dc38f147e0e420dcc0d104b6026c1a281db03711bbe1c989fd0719189e4de862714c60ef2298c267144209aa14ac3db052a12ac29840098f7a002449888e11365139627289c68dd31ba44e146ed8dde270a26fc4df139d136626c89ce8dd71d6c4e246e78eb22712372c6eb13851b8e37689c28daf1b5c4e0436d86da272236ec0010f991b6e48889ca8db30a4c4d146d5902a271a369c2950a6103b607689bc8c4b18944de46d18c4e26f22efc27f0bbd1b3e43389c88d9b218c4e4416d82d205b2365c00105791b1e43289c88b27000c2c946bf903e271a357c817138d1a9e40c89c6888b11144e5414384de050a1b5c36b13910dbe1b789c886e70dcc4e44411851610421b8c37113911a9612d807681e303c44de40e981d226f2075c0eb137903be07789bc8d47096401641bb8376270a226c44d1395112622489ca888f111c4e5444b8896272a0d6c1ad138106a60d489c0892f125c4e644918922273224ac49513991a8624989cc8ceb09bc33a42b3800e0aca34fc49913991a7648989ca8d3724544e546998da6270234bc6cd13811a5636a89c08d271b3c4e04691922e272a345c29513610c8619089c686330c644e3468992ce273a342c96b139d197e4b189ce8c8b24344e5464392da273a320c969139d18fe4b289ce8217042c4df44db89b6273a31ec641137d18ee12d859c8a6b19144df447d8c7626fa23bc643137d0cc631e89be85f718fc4df42b5801214d214bc47708fa2762061c33101862df45bf8b7516e6040414b80c316fa04045b98b7516fe19444df8b5f16c62d3415a8b3101b62cca14bc9bd023e2d745b18b4d056a033e59880cf1665030e32f82fb16be2d7414b82fb16ba1a1432f80c3056a2d3c59a82f90c260abc17a82bf0c560bcc56389ef15911a1617d8b5d0cbe26f45a48b4d01860ad214bcb47169a0a5c15a40c39662030c59946799abe15546b041ab8356270233bc0d701a608e2339c9ad078919c65fc86f917f519be19f842306e919b620f82388cd7002429a4669892e2732315c62b15b5))) (q (ReplayFast.packedGroup 6 0x26f406689bb937a0f7402049b98342068c11c49b7937e04f42b585908b2f27042ec85630dea165a4dac3f7078926ce169841113b126c641c883b047526be2608163022102de05b823c9347270436b859794da165a4d0cd0f066634424cfc9cd0992067c29c499d937a0f744cdc03301d123fe46388fe933331241268c4a932f272404484ff06d526564e787271326197a155c3d90555263e13c85308a2327241ec851093172dd43288b72819f2cc459980cf0bd226f24c4c9c91a6e0e7c15f49838f5a08ec3e9891893031eb43a8823a92fb37746e28dc892e327042b087a30d2525be6e989271ba90da61578493066e153c1b1867117cd0ca6257818f064f124452786a085a70c9c19489d8811b0b4c1b4808d0b0125b6044808b0b0103be4de80eb13e603ba2b3c5670abe043a24ac9cd095e062c24a496b938e0cb468e4969865a34624b3c0cd04f214c24aac3dd098b13141e44751939625e43e9857e8017124c3a8896717ca25944aa800a92cf0bcc005496583862f424b1c9cd1b4e10b46d44493972e03dc5cc438589262732157c963055e15941c2496393820e1401e82ae92b70fa44de49558562030a4a8c5f90b8218ea082c46108ca04142364945831e12fc24d49438ce22f4a49dc2e5127312fc2304927924e249411f493787de0f4249ac0a10b8e0e3248bc5fd0ae2043a48ac2dd07321bba489cb75023e2dca488c04d00a226fc46d89c6921f0f641e8490d85ca0fdc1c9490b8bf217f411d403180621a8a0afc15f02e20cc2484c63d02ba11f2483c64d0c9e276a482c9bf0c9216ec29a48ff8b62160247dca6303a923e6112821f0d9923d64df823f0ada1642479c9bf0c9216ec31e4045805e011435148ed8982126a380c5c10e0123ae0cd88e985361482254c4a91395234617086ca87d30fa446889c891cf26fc2b688e5937e171c26944b5896a270a32dc1e30cb501e604880788cab03341ee83c68ca7195432989da90cb229c43248e384fa063c13448e1939a063c253849091bf0fdc27048d593861bc434686ec9193270c378868d05d5231626186a6836706040d98330916f1bc411f48af8de61ba2453c18502fa0cc20e4cbf903922fea451cc490ed2312a450c67117ce187215fcd3f054f354c6b34101854e040415f42318462276a44dcd19111f33b4681470797f21c1c5fd488d8d02221e3d182f09107374c4938dd4808303b402080e883872fe40e18bfa875f357c1d78d6090ff36e46e4487d866a0dda43dcbf90e0a2fea43ccc3d10ef307c613476b89de138a2adcc490ed6312a0e8cd5f0ab635820d2c1d1034a1b1a439c6e703c615720d3c1d5034e1602437c2e308c121b6147829f08d921a60ec81db04710e8e4e386a714f60e8a237cdc508ea1e6c6e58ddb104911b6237846c90af264c2e382a303c61b9a3aec75d10ad219e2bb89be90cb060c363486393861bc4376865b032213a2430cb7516e604ce09681330479217e33a823a90b308fc1f887e18fc2220242bc76313b5210e6ab8d6a80f301e4352483f995a0b44657483d8536066c1324833897e1a7a0adc16502b60cc235fc7e10d7d20c61ec83c690571a4c0b386949053066c4e1415182a208f2412c7ab0b42135c3a183350a4a0dda411c6870d2d11b623689d882c305840b98330903f1d8411f481d853a276240dc6a90d5a08ea40ccc271879205e3e089cc902b273426087f8901b26fc46e89bf0b8e15dc23e45a58b4a18ea0fdc57f03f61a420f2c20103ca1baa405c53514ce0bea2dec9bf0c9216f431e4803939e0774400c4f309b51a6e34d89cc8ff726f42d887a30c491fe64e6819b0a711a6e0cd84c90a71166e3cc84ec8a07140c2cd416b82e605ac36845ab937a19242d584028aa3272c25789c10d0e24b434d43a7874e0f7432485508197031c06582388fef1e543ec878e85a30b4c16889c88feb12bc01c830a8fe708ec35a810e8fe3028404d847c8fdf1e54276c6ab0f1d0a0e2768282859b2724166839906e51fb60c585408fd706840d182de8fd31f543224137826e04d44ec47e78b76192432346b58d6e1ad411d46b98f82270c35c8490831b063411c47d18fa21f7436e47e587f603041e847df938624bc37b86e88fb71b54353820d02e91f6635986b10475106620c841704711f5e0b181428f9f06040d9863c8f9b26f42d6864908051f2e34d82230afd1f2625287c08f8f10b42098427139625ec31f47c5811a26f217bc9c913960b3c222844d013e0bda3e1c4f305070a0c31f47c18922288c34f466d883a19b23dfc2c30d951ef617186ca88631ecc4e242c7858e1b2a217c431085e08e2280c08906d913d606c83fb07a10a0e27a8501139505264e08283029206aa3ddc033033e1a8a3dbc5f70c751eb647788f104751d2e47787e30db91d066b58d6d073e354c69a8d3e8e7b09341094737894a2734209859e81e326f407889f501d51cce6db8dc686fb36ac6c3837c8e63358c6ba472f9a763552396cd3b1a9d1c8668a8d2a8e3f33a467f462399d23412304c6090c451c766278c628e1b313c63446ff8a6e30e2317cc23187118ae6118c3e86c70d8c60a419d833a2fc2314cbd717e1187e0ce8bea8c3b2f5c5f546138bc21d046b245e18bc21cf46a845e18bc21cdc69e45e186f61ccc696437b86721cc468b433985ea18a468042f58bc2) (q (ReplayFast.packedGroup 6 0x17944df44318542148421847e38fc615cc11d4abd8b8e2422419c427106517de2fb85fb04752aee2d3863a9573066c138402b937e0fec015404787ae0b3c0234aa9867e0fdc5544ab797a618a44e08c03180a070c5f2861c8d8f0f7c3634ab58bca1e3a559cd671ad218cc6a5872c86030c041914ab184f2162c133405b93821bc4341869480af016c02b89be955f1f543c14aad87b62762555c279019a099a554c3d7079d016602c89bc954f03344aa40598b5a192402c4aa5885210ac30149f9937e2374472421b843627e410e4a9b906a2a6a551c0d911d52a86624824918950dce4e4837113f20dca54fc267141609b254ec9cb153725e43e04a65939e13bc26f47558eaa31046194a5d8b121362368c9cb12f615fa0c2c6d1030a18923f4c27903ba09c23e0c9cf0c7e29d43214785935a099a37bc34f13691bce4e586f70de61b0c3788401047e247c3f44383939a1f042cf869f09861f6a0ccc38303310d361c1878485f30be41a642f385e6301a3c8c0c3181106660cc87908a1306646df43678a12358c6bc436586ca20fc1b38cf693ab0d9467947a986ca33c2284c50913a90dfe6be837e8c07037452e45e981b617a44df428981b6180c4df4285850a270414487a91379180606d8601137d260e4bc8982887700545324067887610fc03349e184f221a413549819302272a280c9c909fe14024dbc4af13c126be09d89b69267273449984130d3d0ca619489cc90af065c4d747ed90ae27123dbc7ed1399154625285508d731ae44e6474b908a1d2a20bc7190b521eda163c41705c60b1a3e4c7c9139912662618498953326f41ec840a8063013401849e38852278a2e8c5710ba1285641085b3104e209247dcdd31baa172450a47d788561f5a47cc21f1392089447d88f88177105c1a782e30bad02ce05980bb08c52a5e38b867b0d6219d239bc737139918a63a48628952b169c2e284a090d71f4c4354a9381b20f2a548c97f0c812a3e4c98640951b10a4215823895171c6c31f4a8992f2273a543c7ad0d1129fe2f98a7d8f621c9c2cd4a7b939a29e6252849094ef10a44684a739af60dfa536c5770ab129ae02886a294d309ec13989d894cb10bc4684a618aea1f6a33fc68f0cfd297606f8238861715941854a59905a273a52bc0cd01e529564de80cd01d919fe33f86748dcb1bd43724a5382e205743764a4d87fe0f42525c0dd0d49292606880d5047110262048784948b33946764031817a06240184579866e0d8c2a781c317c9016e02d857913850a964de80830549290e6b38a4193aa35dc284491d923a37522abcbf90aae2fea0e5cbf903962fea51fc9bd0806296c02c48b78dea22da51ec7b30f1d1c8e3928723047507fe0ff823e824b008400f8b7516e6218409289bd131626fa4bec97d0b4126164c2868a8677343c19d8d109477343c5208d108e631cc41be44df939e136c52484de91af271c46d85770d4d1afe4e388d70d7d28e64df88db08f928d646d88c71181198608f86611379019e115821500ce086a4efc9c5186618d461e8c5288cf13042338a3f140d25ae4de8b4913bd17d62fa896a91ff25fc47f4a33869211a627984e2816b118405a84689463272c341857e945f03344c746e393861bc434686e288b727142e2872b08b51db66248c4b0c621db44ed4a23834600340198a22852f046c08e8297076128b662c8c33187928a621487bc944708e42c586a2944315d450ec6ad143715840874a199146156c11f4a15890227622e8c6ad0ba1284e0688a10835b270413e81ac9423026c3524a0f833236f2504c5ad047d281e2608468940b181c302823a8faf065c3eb4a0381ee1912500c5a70fa608ea36dc6db13951f163cb85b10c49022e04587c48357270425781aa93ff249c001823c8db71b6c536869093fb000c1d4823c835700e40d549fb93921f4c4bc81d493ef00dc11e49f5810e0dba4f9c607063d27be67c8d1b19ca1c7a471c225047d22be06688e28f5f270c3d788ae839f0cfc06683f7121d07365fc8bfb039a073c11e458f8c92163a4f6c2cf094a0c2a4f5c9bf05f6299423b49e9842a027410c49e78aee0bea4f2c11b023a27620a2c14502b305640a149e386820b8c3df40e581ca08f24f0c9c1094a272c343892d0d250c763da87ee80b7016c18e89c693bf040418b891316b927761ca883086d727244ee836a932f2724044899709fe2776521836c92c713cc1b64825850208fa3c1c9c911f61b321c2c3851b9a1e944be882488df0e1423745a3870a168a204c4090f050df64b1840906f914b61c2852c8a131024284474989261d22304c83f0c110bd6249883f055e0bd4682434d907e0d322c6c493055e16346344365907e0d923adc83f0eb50bce24982f28563124c158419d855e124c0ce40c38926030a19cc493107e0abc19c46ff89260abc37f453f89260abc29f45e1855e20fc24985e086f70abc249883f06f634aa30fc2af0926187a2e1c493055e170a4ebc2af09261634631436389260abc1b1433789260abc19b431789260abc18b410189260abc080453789260abc29b8c3e8ea7002c3a947ab870a1eaa25bc385096d1d161c287448b430e142d0479192c61e423c2c9630f090dfe204837e870710246c0838293ab258c6d6419992c636ba0cac195033208e24e9c9c9059e0f5c19f836c93a3) (ReplayFast.packedGroup 6 0x17602b805c89bb141427384dc96cb01941c3489b91362cc22e1c5c30c112d8e069809b02150b0613b81dd058123a606c88e896c3270c3d888c8924f374c4938dd496b703044aa46bf8d7e271a34cc6f10d061a62564cac913851afe41086be892735046a98ab30926359a3ddc04d017a1eea5acc5f704762d5e2b9810e96ab00cc0164b5386a20f7406683d08da700cc35143ed850e0fb456543e187c21b4a5a8c71f0e412d3e107820b03a91c46388871304751b1e1e482ad0d8d029e13280a704cd178659d8a4716650abe15785e11a9618cc3984b4d8296050a5a5c91f13b52d162b1864b0c4d2d0e1a883dd0fc919d63478674889311244e54b41880e2cca59fc0d90fe91a064e086f10d021b5a392c28d04e609b22e2c7250b8925a65f28969138505960b28402967b077c393827704cd0fce1f983d30791226e67d89c719ca0cb444d4b3b87d2231c1e34b39918e18922e2c5c515750b0614d82c0966f101c1fd88f292d3187c4b44b358aea043a599c3e9118e0f2258ac0df10d111c625b866708e10ea66af83a91ac125a62a78943019d23d667d89c719de340c4b448f391e623d2561c13d11e927f66af8d61075e27f40e847018b4e1c02533c8851411297e04587d30b01285e3e9878293e31f4c3a54535828204fc2c7853514be23ca126cc49049a312a4dac58f135e15ac43eca670a6905561a8815482bb05740b886e89003273c1a4880084ff09fc11f465b867e0bb20fec1fd0cb520fe16f83c48f230d5441a89b4808708840d2823e805f00bc0214743938615dc2d74613904208fa2bcc28d04d1124e1cf8d3488e3135c292887c88df1d0c292438587f611c21becb150a120e1423789f0819f285c0678578855f2b0c0678a170f220df441f82af0926184c6ba4369942e033c1b4472195861c8217aca17019e1e4417a458d819e285c2c6477395861dca297cac30a5d0676067819c8dff033c50b86fe8a7f033c50b853e8bc32b0c50b80cf0f22178230fc0cf0c3d170e0678a170b85275e0678a1713ad0d8e0678a1706c50cde06783368203033c080454f942e153a29bca17019e14da3a9ca170ea5002e50b800b183a30c226bcb1509ad149658a852496632b0c6974b2f942e306a596ca1718312cae5618d3096532ab44ec83ef079d0246048807b149513be28184ef0c7d2c9e2a4863c8087010c3514a0d878e28341e74b2587fe03641e2481f8ebe207a01ac03515c91fd61fd852886f70f743fa4339942e2b0c06783390e422c5c1bd4927959e09fc4934b2398aa307c3174ad195a225e404489c88e2f15dc0bf87da848b09144ec431d8e2e0c72386c70d05f12a2e4e7897b15152c860a58ad28f9b190454287cc963f16bc0c94b1d937e236c4f34b1b8b82064a58cc17f15c12c5e67c8a3b19f52c5670f851d1c4128b66218a2c96271ad43da878e849b0934124823c942f303c0ef8c10889b03341ee83c68893113450b844896230fec4df4b0f916a22940ea471d941e372a0c9c7fd0ffe08ea0c6c1930319159638e8608807b159401e89c0961b17c43ff8a20961719b44dc8490932f0f9c4cb4b0989621a824b5c9cd08361f2218bc0cf137e2d744c5833681b7033c18b896a819f2cc459980cf01b626fa3b5c7a91a0d1c6620d83510ed51c5e38b87190475299620d8a6484870e1c12182d2862f0c5c080898b16bd2c1e30183f715bd2c164e684a508361a7a581c4af0d4128064f2813705f516164e4878314021612580c2a10efa14823bbc2850eee2a7a57fc27703ba054a47fc2d1059e23fa4cbc9c9059e265a556c3d3155920961d488991049128605084a1138916ce68785b31a212bf617c8c5318cd2bee6878a151a212be62c9823e95ef0d0411c4af593122902579c423122a0e3c04a823c91ff23fc4e442f98f220be2304c7910c110cbe3c8832e8eb31e443ac42bb8f220aea19cc79106710dee3c8837a95e30b942724a358bce28d2577c9c9047a108c164837095db140c3214825904a08f2575c4a51399231625f88c495d3129424d40e1917e03841e34ae7819a26f2572c0d7009a1a8a571c0cd01b226f42f4880c95c3271c46d87da84031f2c100823e80cb0e4c032838895bf0f5c19f83d095bb273c4bf882d0d112b6e264853a8beb34242fa4453939e20d42294ad993960534239844a95af18cc6a5487798ae28b431a887695ab13bc287835103ba138a569c4ff04292b46281897b04292b3e2418485047910b621689cc8dcb270c2b786e4959b2734257818f092129864e187ff14c11c2e5fc870b17f507864e185770f6a07824ffcd0f104e34424f8cdb31b711ae64e686ab13e21ae2415c4b1094a1912306c48513fd07fe41581ff0d29182e306860b1345203640687b9137d2b2e27586d290bb217442d857e8a8f27344198a1f0a8d2b262b786f50dd1282650489c8958f001411f4ac5935a1c6c18e49ff890627fa557c08301e524e649c84bf012f025c2354a0994120fd2442c9c9110a2aba095c12102561aa433e868f10bd27c625789c0822b271c19089f1022901564e384cd00aa0c6252dc9bd022e0a923e6c3550cbd01664de805914b61f323c8cc75050a31ca061c7910186289c5f740c38186301a513cbf917f62f9c5138be49587349c1aa8d2490bf1eb442f4ac18ff6063c4e046578cae197411f4abf937a)))) (q (q (ReplayFast.packedGroup 6 0x273c5ee89ad133e02bc215835305be1b7c26486a107ee0144172832305fe2a941e4499f97ba13244cf8539032e0b7a0ffc7d903fd2f7634d8851139e26b41fb8aa507892f6e258869e90a3109c34d484f909e214436d41bb8b8e2712055c0ab03751afe4e789790d7d2ad63cc8ab4951f273c3938a8e97b3064c51a41c58336126a05cc1c5047902c605c80b088c7120423d89d8816302c42314a91939e1c6c548404b847a0e1c02583229793032c1ee83d08dbf067c5e4424b82d21b7c08842478496091c11e4bd7914225945c74bd59bca16820b8c5630c4e05c44d1491d923a374a2b3c5670475143628689d8979f143c49d4b0383162c0a1f6c4ab07d922863148b8f11422c2a5e6c7b305311fa605f87e8979724b434f4ba79a96124c3a08a4106fe2e9a5e4c197047127fe1fb83d08fd3066c14d87e8904320d41aa88de8ecf33e44e387710ece343c68889ff1a0e20843d48a19178f314c19747bd8f7a08e22eac7610ba92f1632880f296d7036c5b54bc380720f740754bc18b8e1b9a5dfc9bf0f6623ca1eac3d507de0f2a5dec8691571130e26189cc977734743b94b67968e26f44df8b5d16ce262c5dcc5650c6a090a5dbc2430dfe18d42b24b6b8c522e3a0d6c1ad13811b262ad89990d912d8e4e389c30f6226fc2ff85770b5e2c6c57f487b90ee2d8c43d8b8e91cb15ac4724b6398ae2dac5b14b99938e33ec1968b98976b01ec11c4bb3939e1c5456e4bb1883a1242558c8691561219e4338a3896c7315c43b899916c51afe3d687c089f72864001824c87c3026c37d436189f60f82187c361061d044e35f823e812b02540894bab87aa24da5d0c28d0fd11c363868ba105f12e8e2bb817e973f07f4375458d827616322a6c5ff0a992d966b3837e96ab02fc5aa4b1989260dfa3c9c8a30c21100e3c9840295ff271c4e189bf0f6a236c58c4a4d81822932505c9d51a0d209e6b4837e8e6b063c0984007800e276a387c18f15fe282c5d544df8a0625e426f43a3938e15bc41383a289b71c3c40f873486ef140c4bc84da866b0cd41bb4b63839a2e3a58dc9bf163628e2528c5a70b0105760ae823e8a272004528851296ab09f40c38ba2968b040430e4b2f9a3a2c42449c3d714191c4e1a888928a270d2428944b79b7637246ee85a1096e0cd4389837696572d9469f437d9a0e34743b9877506f92be601c83dd01d1288e2798089043104de5ba813716e5224e28784d8912326fc2bb87b913f10b060c382c086fb340c5888b871aae0df2399cdbb1b9237742d084b706c20c3c389cb770a5a375c6ec84751b661cca379cd591ad514966eb85248487307c61981888483090c12082d28b8b04fc09c8a08849f17ac2e242459892312c12782448d931c4c5fc460d9ba618346ea452987ee14a229ac56b0dd1059e36481670de508be29a89be845b22441168893045e2be2098c1dd155504ae098872902551d66008800f14450d963ac836485770aec1b2475b8eb21d6a26bc2bb0eb50d8626b8360866b135c19a477396561dca596cb2b1a892c465958d4285e70bcc59740c381862cba197cc6d065d2c2e6028b2c877712c41dd466f87b219ba2a4c549137d2b6e58589cc94c329844e34ad58be60d445884a5d94ba273a562cb63137d137626e89ce95372d144de46998d3227023e6c7cd139d105620a8ad4906720cc4e649d78bfe2b124c4cadb1399261654d89ce8b5320dc2d440bd817a2d523bbc1df0eed215e42b89c2858f0d04163449389262622467c07d042921865ba8b73173e2182047c08b0d4901ee047807a8c13233c4c2418993ae182201ac18900692ebe3d8870f0f1d26d6629870c8b1b26fc09e89b485f3163417c47c58f8a26f25d6c5ed0be208ea5d5c27703ba09b243ec9bf0b1e21f42c84ba98a9e18aa238cdd70b4214b42384ba7941e36e46e58dc91bb6375c2d08524854f0a9c1bf4ab7956e2cb2598cd1b16612e961a88b7896cb33b45cc43cd867e0f5c1e6493585ca2d92333c9bf0f72146a1c9c6ef072624d420384d2824f2dd40938b728b6f2dd45b985b710c1149625b852d09ae199c1b08525061d2e8e14d8270882f170420b4ba18c6a30d25cfc0050cad0afe15f8a40973b14246e54b9b87ee2d4a588c6010bca2c441e24a3b99ca271c67d832d16a1184e6878d1113fe184a312c56d13d505960b2862493df2cc451d89ee9733340c5c34b97851e21a41384b8387f62e0a1d6cd5f1ac20e961d283ad13b126ce19f80e30df505564e7850f02a9018e03189b2972b0cfc07183929727146c4e3437d9ad634fc5398d530332290c1be4b9198d60cba5c6c0df05be2e32567cdd3159e37522a4c8f30b1e15225c7cc0316592e363de86029717139c2714b8993fa1cc2389c52317f516a62d4871288770d5c21d8238970f346459841ad807206b22dbc2810cad16762db859c970b18742a7466f811219ba389c71312a12e0e04d838897030fec33b83c4942319dc5084b7f8a9e30a25bec7b514d92dee2a7862e904b357c6b083af10492de61fd80d9078914d62dd853496ef199c2924b7199de340a412c89f10492dbe68c8b311a7d23d647a8b3096db09345b5c0051431277e61489de9647001430849df9866277c61e8b2296d3319c17c40e58a9e30a461e407b80f61a92032c39300ca03925b3cb47137a26fc5ae898b0dfd) (q (ReplayFast.packedGroup 6 0x10ac29c441988322d322d6c2630b5a180a49ac9cf084e0552286c31f139d0da6282850c80e3036c03840cf86d2033c4e047a793962b6451b87a692570b7c5c0413f939204e409f83f1105a1b32468c55b1389229611d85710fe5228646f89c690a30fec56f42f385e62fe406182b117a62f445128bfa905f03345de46398c720be20b8c17113811ef616f87bc905709cc5cb4803983626f21b1c36312b50656008819490030d8c60043c3878626f2043c08713911a0634089c0892b12544e647cb90a2271a251c4a313991e9e5ee89ca86c317941b04713978626f2345cbcd137d1a1658189cc8cfb2be44de45138a26273a2e2c713139d16b65d889cc8b0f05042e24545939e1a14540863e8a6714cc4e7410b8542042a195c7a70655093e417824e82a305446af454198122f5a277c8a1156d119600e801901711186011801f0171100e20987c8829300e40a442c993920b241cc8372878719342014319807603a215ec2dd08c900fe190803f063101ae0358acd138107a64e68539143e1a7a035c0dd01be2734230858903d2005c452806b078622d415e89cb171a0b4416189c90b0207741bb4461939a1184552869f139e07a400b88a500d622d457589cb08ee2e32244c4a50d3d0a5613d829488c3273c0f48017114a01ac4e683c3116a11845528477171911864e689cb083a118424482c50bae115c224447785a20b0c2c389c888c3273420e8a7a83d303744e680df078607a4301826f01ba27344dc80d9137e01ac45a8aa50a7212fc4e3819312a227120f4c9cf03d2143c52e405b8f32016a0bcc92b12ea05e2222c9cd0c7e10b42a243c1939a18fc2168540877327d44e443b387660ee21dfc649147d0dfe5f589ce85c32acc1bf417782ee271a0ebc683056d05de49a82e5064101c64b4846080d7075c30182e102ee01ac03889c30fae2732170c177102a270a0ebc17713862734214881482ef0f0c1e08177138e075c1df88d105c2271c4e684bf0d3e0bf419043bf81ba273425f836d937214e20ebcaa5139905e63d3868a82ef05e44e687ff0ffa022c45d83c3116a0efc0eb8aa502ed075e4e482cf0aa505de4e481d71396033406c89bd0786200c3d6817717be27120ebc0d9019a26f40eb826f047605dc5ef89c483af272404583c3077e180c161836d132a140c3e089c482fb26fc324817d08ed05e64e68aa5116a22ec3ff80cd137a169c0c9826f0c0613bc3fe881b0b5a27341e18acd102a05e40eb89c301b226fc2bb8aeb126616bc4e241d79396075c1bb84b1056e22dc3ea84450f9623c440044ef939a077c0ee825d0e7a272c20e8a7a888b27344158229161d075e4e180d9137e15dc34f84c30b5e27120bcc7ff0ffa22ec45a80f702f203344de85a7032609bc0eb867d0c06272c1628aeb09de11122fdc2850f3209aa0a8cd61075e05422ccc9bf0ae217ec2cc4c2193920b3c2804c1d83362a9447643b7876e08f24fac2c306d91efe1768603154a1efa1dbc9c909f20edc4fa4bbd84f22ef24cac9c909e60d241b64087810e0e741b74647932a273a03fc07f14250af617182bc823f11f408f8646835b270425781ac9837032c4ce823897af2f5c55b4c1993821e64355859680b72704355805a982f272c343897b0f9530564e789ad108226565478a851329304e3d689ce982325ec3444c0f92f2225241eca49107930364d68aa8806f27241f3803715dd28c64e383f705b1089610782250d5d12b651884ad0d210d064e4834105860dc2496c50309e61a12254c92d0951302e4e684b1092130265c78671156d2e160c8849088c32f944e189c117a219c45c24097812e1182603c4b9097a27925dbc1dd09e627a2340c7a30d01136628e899309b11e4e5db87930ac925463958950980b0b9449c445f939608f4165845e980726f401b811901d530064ad8b68974f1e6c5d34bff9ad229021dcc3b9046d2ff602084228da31a1c3684095937e045c04a4bf78466276a24ac4c1092929ae11c8195832a29aa5ebc74913862f9c5f78bd697eb309c4e28c4310ed2fce02b857705b12fc61e284e10bd226f25f6c40711b20f2a5efc9bf0f72179c2bb8a388157015c2bb80aa92b7036c3a48bef171e277a44ec35501820f745ef4895939e26b441a863e800f22541d2889d000d1ede25d86a08e1b273421487b68c7314fc3864189986a06221f1c9cd082620520e6c9cd0826130424b41c987c6256a05ccbf917f607344e086711386072405c410b814218e408549ed87ae27b25f5c7270cbd2fa606583d9067e0f1a5f1c1db131d2f860ef898e97bf20d41fd83ca85f3036c3a48bef171e18742a789df183e0be46194945895e25125eec14d08e6111a428c40505b11cf64e789790e7902be05784c9082612940e244a383361a821b0c7b50b350a1e251828706c11cf63d6863e8c1328ec39640ab81560442125c2a10495020e041873c815f272c3048851139e25e40578bdd137e0d5441a8b7897bb1a6c21687c11389214630489cf139625e434d842d015e21443e089c4852b13f414a485190a218244e780af107620e43ec89c5156b1ecc3938ab4933f23f4480869290a31a6c21689bd1396182405789c5130a2a9a40ec7f10e05204629787748c13109c34d432b92561822192c81116350906192832b0481091e146881c8483091c12040af90a2) (ReplayFast.packedGroup 6 0x5a415c85588edf27042b089a28ecb1d943b78b171a0d1a464f389be8c3b036c30e4601939a12bc4b444ed97de2e3a10cc0890432288c57644698f6213b21c9c9c50dde0e4c4df411f937a047c076445d831e036459e89c4886b130c26089c30d561ba2219cb3913790b9e26184bf02b2271a14ccc4118ad019601f806484c3246c49089da841f049c5b6420b937e1ee414c4027951a009c16c4175954a2732035c9cd00d6273c0ba84350866180a0bac2610b8a01ae4e68aa51102130c4e684690f162a94131881f138e1f7444084c10d6a036430089bf0f6a15dc0bf82fb01be05d4173841d1396098422e816902ba1f6c107820b0422302c035869d02860b7c34886b501b226fc3da80cd137a10744e58601150a2b3442f89c10f061e644ae89530f1d1a4634889790f7e272234ec69d13952206131848e88bb1ad406c89bf04c62a9440f89c70aee1ed422e848e8fbb03344de80d908d2098c4e68aa5103e271c26889bf0b8227123c5c9cd154a033406c89bd137e11a4440878b06c22b344e0478b82ea11a406c89bf0f6a03344de82630c021e2c4e68aa5103e271c2bb87dd138a1644346845d091d220639389c48d5f1f6455a427f8e1609fa26fcaa5103d0ef609c83bc88d3270c4e68aa50982098c247417582ea2a944e643bd82762b0a113c50f08d1087e1de89ce82eb09842e28263139a20544e18881138e13a42488c0b019a26f420e89cb04c2180425786b913821e6406c89bf0f6a15dc0ac86af02fe05d40b48227043e137c34e814289bf087c11380d9137e03344de841d13960984300860310be00044e484df0d2223e44ae895310762c4a34ec0f714062a1434e488184c6207a42fc0dd01be180c42ac2c30f79214e41b8700909f19c44e04817938a098c40b881f138e2b8c40a89c2909b15c41f88a170475207e4e684bf0a7116662cc89c280b7016c4e04817954a2732405c9bf0c9e234c31e46f9939e26b442087c68873202c4df4437886e10e410a441d8df2273420e841f0c051f164e389c30aee2bfa0acca6d1385051e0a381588a9f033c2a78709824a1c1c59180b8859b272419f82cc8df3098c23c447f87ee2cdc4e3447994f2273214bc29708f211fc4f2415d83c2057236bc9bf0f6a17fc433468b832214e233fc29f13c905ce0bf82fb02e608fa2dcc81b0ce916b642588490fb1149e0c984c48797101c46d83ca8807265c4e443c3937e23743454387834e075444b823e829305244e042db8042008c4e3838705b612fc08a43bd8a1e149a0c0c6eb030215721bec9bf0bfe236c0bf4183937e15dc0c142b3939a066c4c441c98392273212ec1c9139908d606c82ee83c721a455541c9906a0d540f189c304ba078c4e18835154e26f43438235137e0f0c44385b10f4620ec4bd81c907ae12cc2b085630f5a271440f87d50b6a08a4201884e84bb0f1c552881484a30c1460e41e38d0e078c41a882d154e26f43d185b112f6317c11a89bf16ba0f0c1ac8d4b10720d5441d881b0b5a206c3388aa719ca04043a480c300162d1c4de898b033a1504616875509ae16c43d18d730bc615841de87fb136e192432883df10aa213459d8c1d079e34d46b08aa517ca01c41fb83ef07f230a44e38cf9145a2e446f283290d3e12443d48bd10d021b5c25c825d04ae094468388010c261be43b28ced05660df4706850f09c62b2c27389d88b5b26c43d6867f138916ae1fb8b9287871c544e24235906a0d545bc41e383c620d4066895483c720ec41c87d90f2a0d544de8709137e17940f185610ff626dc1e18b3a83c71c244df89bd0bca22044d389ab0e361a1c4438817107620e43ec885f03c608d4343871b136209bc40b89bd110226ac4d3888706aa214c59d88cd0b5624a43ae89c48b571b4425285ac846b1f1401e82348787098c5528490846b26f42f28795153616c438d8687110e25ec2d58a3f078608fc32787d5046a16e44f68c170db624a45a54235846a08a4483892912311c2641a80d90e11220641d88390fb220d41aa88810f2a17943b189c491032de44df4817907620e43ec87950e3620d41aa842d0f5a254c40b80cd12a9205e4de85ef0ac22de43fb89b7137e1ed440b89c28b7f16fc4448880832b0324019819484ff1c1c13f80b8923f07744b347638e4e28f233cc9870ec6225c1ccc91f0db1054633c800302a10e3616e8399071928ce15087b104d1125e25884c3092d0d7e1af89ce8e7b1eb4545470d825608ea2a2c089176d129e4e788390e7900ae4df809b00550d7e3d6897b0a8900c601884a7031e0732018c35f006227244e587870f1a063c51983510e1928ce4e7897907811c3638682c1137d1c362ff85e5089a26f21afc70d06be28cc4de8a81137e17fc2264a81946626f43f4870c94671c342f282c1137d1c3601889c90c02273c38685e505de26fa386c0311392273c41a8aa7137912ee2138a32806312ec2ff85f3137e26f45aa80310e1a21a225dc601055a13141fd83d9157d0da625d836894bb2ff41b74a25939e20d439e4055938e10141728054943f0b9c57849f995ce2a624fac461134106ee4df82a1037611f24bac26512e926564e4833f010d25d615089f913891b4636889ca921f0cfc48746438112085456884f30c851a4e4e087d90d2525a64e684c1084e125a4adc9cd0d0a02bc4e04951939a))) (q (ReplayFast.packedGroup 6 0x112a0a8ca4102a2359a280c3d90a0102de1b78041016d21564df8b5d1316187a419cb7b12ca18ba0d6c1ad013206aa366c9c9130e1b322f6c5ed1575112e6198b7a888f112c51b844683db26fc2ff81ec820304045c78b0b144e2d12417c77f17de2c2c3c08bd3168920164e08bd10ce22daa0c3c753030d06763bf819c8fd3347c58847c59a3e2cb23b9cd1f0ee51ea668e8b2c8ecb27543b247a593aa34223bec7a90ec90cbe62a832e8e9331545b442f385e630aa388c2f31859002e179800a8187030c61546ef818630b2315c0c30015033e067862a8c5f033c3174629819e30a206dc0db0c511b9606d874882030404314467d8962130c34f467b8cee279231cc7eb13fd180600a8854831b06344e645f5935a28422d5c881139d1626388867a870f0e1c4e44419802610622a9c5f711490d8e1b1863882e305c44de454f935a29fa22cc6a908b115062f386ee883f1b944e142b982c60ae20a3c41f0342051a173c4c105cd13be60789ce89af29944e744a7825e129a25dc3fb0b5506ee14d81ba80ff0d1403f40d5964e26fa017c0d5034600ba160c35311a50aee02b82a1020e0bea13ec83b0aa505fe06b802e82bb05fc0ae41ed8f8a26fa0e9c42d1029061e3aa877d057500c60188329138100c601880c30e9204045ae82f317ca0ac45e881870582273c0e984bb11d1074e17980c30e922f94158810116ba2f4414d80bf04fa074c1798be501861d240808b5d05622f4414d80db16922d7c5f381df06c222bc4e641d395722732018c00b0062271460f81d309ae1d6c62f8c330a9e17d44e6403198561d5426b875b18be2fd40188c5f03da13bc2a082b106522f422a0c9c50b122732277c9cf019a0f744d684c483db2d742a08601139d00c64e2867d139e07b4393803106c22f9c27784650e162db43d244ef971e2fbc158832917a100c6393879916be04043a484ef17ae1e045e88469006227323d2cc33053119f65a18b5d0c01150662f89ad154d12ee1ee80cd135a13120f6cb4901b61d2427785410f022f44066827d0cfa2d2406d8749097627146198c4118ae31244518aa103da21840ce8b5516b918064e681010e9213bc3c08bd1033618023bfc1010e911c864e4839512cd17d6390819b0bea0a6c3dd83dd0e3e20ba2facb5d020213bc2fa8bd1095e2a9c4d68969139d1c863c082b106522f4238fc34f0fc917d63ca84ef17ae2f443558031175d16e64e28c330c6a0a622c4c7e913862f943c08bef138221ec6198c408a9f30b46208876897726fc5af89130339074e61989c500161d5c3aa8635183e30aa073c329138212ec073841503a62712073c83506aa039c1e241d381ba272c06f812b138610bc40a40e7939a109c25d80e713821aa440a89c281cf25844af89c1097616241aa8839107625844af89c10976153c4e681d30a1e05a41fc83ef03ba109c4d184e701ce270c2dc89c48b1314f420a89ca81cf066c2988a0711da039c534454f906a2a9c41d883913821f644ac8835137a2e944df8ab5138912ee2c489c7136220d45d289bf0ae620e44e68aa7137a17344e0856119ca379425d89cd0336150a25dc9c3144210545e882b10186002c41a882d154e2d1c06d84ef185a1d545d28b5d138226f418b854f185228b43ad89bf12b225844e1836118be2e443d4876517ca262c33889df16d233b42fa87730b1233e4681883b1072206c0ee89c71ae6352c4e58db30392090c38f89ef165a355c3bf84091b8a143c25d8d350e421a6437883bb0f722712390cd4b0e8229cc5078dcb0f4a1c846888613100a15744e247218e42124c5d3872d1482374c6ea84b7090a2e22282c5051715062629f81888b1320d41aa852907ee0f3c06e80df139a162417284bf10660db418286ca831b12bc0c64a6f87ba0f220c4cbb9031129b610982490dd5145e28189790a2e138a164c9c9067e0b22526c7d3034d0dee168837a947b27342608684942f273c41689930a6528462168427130910e64df85710f6a10e2382c42d091d09fe6e98dd5124a120c5fc8bfb08ca09fc49389c10e0a070c4e149ef973227bc5c34a038a3a143c34449e781122b4a4f2c2df176919ee11d867b0b710db61b689cc936f13cc4d1c42709c5266e5c38b31162e1c7a265c3dd14990ad626582b4932f15944c4c4650e162db24b3c9c907ce30824aec9c50f721a3c15145f9937e17e42e088668e0326fc46c820a8aa71cac3804081939202042a9495384c627fa490c40711b60f3a48dc9bd01120f9c13c899a9233109c11348d3802a004c50848cd82d2225e2138bce844f07741134889951a24ea440c993098e197a372cac914de1b92330cb7516e604943308afa9027130c02b881305ad1166347845890470a3413447698962129425789cb13821e8c41143438ed22712113c343044d217e4e7882d15210b5e4e383f705ad01de43480768fcf264c5e047dd87f60d3c1e24477858a11dc4e54117822e2aba377c7b90fb906360c686a08abb1ee43f3439187221bbc050851d0ab91f762bb88db0fcd1e064e18be50ce213b23becbf51721080610081c084bb27340cd87810efa273c4bf83c104ba272c25281cc8fb7147457941a58442069445b44a98952167a3dfcb7d13851e2e25c84bd13b101c6038862e8ab32c244e642638ab2098c4e684bf0a71156655289cc8573) (q (ReplayFast.packedGroup 6 0x224020457988de0cd203cc0cd10d208e416f807884eb09d42bc47f78812215c3fb4a278eea289a54bcd530de62a4e5b2834d12c5219e3dc88668557101c46d82aa9523022433547b791b6179c47944b78f3e12da2d0c9cd093e1eda292c71d1bb616843bc8a43081236e42848dc90a4927de46c8abc854b03bc15289f695172d44397412d825a27aa16ac2d5047d25964b280da82bf27340cd854282b7057c0ad86968767357c1d98d60837723742fe85730375159e485856695030f741e84a7f89822ba253cc19b0619291652287c494d329144b341519b8a376c6ee8dd31baa220c6e4848502a1289e2048a26941f1e6c5074a5d8ef21bcc4b44a518eae1cb41a6882712c525964b284ec9483354c4498b6e833b04044b2819c906f1e7c41b47ab8e9a1eaa3fbc79b10861d34539871d0fed289e4218a26946b33943be4a278f3629cc507c74d0e3a0c3c6ed879c93cb210c4b4c40914e6258e3cd871d106f1d343fbcddb0f570cd43cec5a108dd0d9e6b383668a1314243ce47958a1237323c6ca0f0f391dee6ac8d6c8eaf355c3bd47559aae35b23a9c7530ead18ae31587548017002c3aa474d9c1a1eaa3a2ce0d0e8911be706846e8c77022c31d4705935a273a0aec15d138519ae52e89c88c530cfc5324601802e18022f6c4bd0cd5073608081cc8b5b289c4df455192c6272220cc00f083114de1998536894f27944e14489906e17b2223c44713950c9e19389cc885712244e640cf8666033a20bc1910e090d7e09184a6832b00340ca433381b618a20e2c41309820712174c079047106760ce8b8e842314bc3bc41ff885a14e20dcc9cf0e360d7a03ac333062101562528db2806b27344b4803500aa06e455380750f6627120dcc9c5006a26f42f28969139a104c4e580550d0e1e5421389cf12f61304216819b0f6601d455283290cb61314251855913920e9c2a88c170ea2105c0ff40758f2a109c4e7871b135a0ba42d687c680c308442724055939a27042608684806b00d4553803512d227344df8427139e1c6c21689ad08a627243dd81b9151900d64b489cd085610a44df8a49137a01541fd8061139a26f402a8035137e25a421389cf0e36104c4e58429085607243e3878d00e9018615689c880ab00d44e6896900aa109c4e7871b0826272c4bd842d135a10342f987c71096212403087f7152e1d344e24035937e270401a89c9067e299201ac9cd12d2109c4e7871b0826272c214842b085a13bc01a4a1b85da0f5c490806a92d327340cd84c1091d247641a8a348fb72f1c31a89c480c3212c4d6819300c1015602a89be8cd7145433540618be61c6c4258849063e1fdc03086b31435071625281c48e1324744b482d50e1101d6495804d00e91c2e383870b0fb51d066a5874093bf2e1c57a499b87ee2b7a3a0c7410f8a355a476cd4b0ef61dd46ab839f1a6a092a3e2c7a911da1f12332cb750cca2dca4adc91d12d2276a4accb7516e6049c332882492470fec549483b86a20d543e044179076105a2d9ccef1a0627ba1a1cc4b06863122011c023004216ca449c1390276184a0a7c141029e184a00cc019003616ca423c9cf108e0d7a42bcce504951fee3d68a168fb72b1c05c449389262902384cdd31baa24744b789230ca51b8623088608cd3278c11c461182d212722d2c9c117a21c1c4ac44c987b2032c4ff4495933634fa01ac035125501d603a892a822304444e643cd970e1f1212ec7070c21092e676810a839b2dfc3848628837f2dfc5d4418b8c46266a088c4c912b5018603087b31389042e3d287e880c3015c15089bf07f62b1403089c1006a2734546849480c301844df8ba5070a0f5c12e89c881eb0cfc449407587f61eec06b819f0d460f341e4803d13920fa43fd406180c21ecc4e2406194a219a44e4818b13821b8402b81cd139627344e789ad0be6066c4bd89bf054203644f184c110ae06fc07a89c50222092c03a8061182a13c43ed835513be0fec12c810b0b4a1cf23edc9cf0fb60c7c12c81b904711f6e1fd87db0c8107364e684a503360732532c3d709e929464e6819b061b2734213830c8cd3273433489cd0336150a334c9cf135a20d44bf819b0781062e4e6818b0f6627120c5c9bf07f612bc0c582a100ae130401a8ac5151a19a2296cb771bca14b251bc84b0f59042e3d8810b009a270a217c50f085e11aa4fac62f0aca33945a889f5067121ae41c897910d5289e3da86908457272c1158880915f2f944e1882f0c3e22ba43cc9c518661c5443c415182a236e2510cc1f10ed28463198d4b1aa5258e04489628e7b1cf44e745b98b72307c5fa454981421522503c19b0399140628089c893cb1aac5b046618c3a2dec2b28cf9138e2d443308338907b20f44df49df82c60d161a28af681a310b424784c1139901ee06881db00f5275602b8a3082bb26fc2bb815d0d21261e4df85e50b2125a66e989231ba9124e6a584928c27184c19689c692cf2eec476877286c3066c4e18361031e27024b0c0db0f022f4a4afc67112b32d145bd482f97ca20ba3f4cb2f0fd223b658b8d0291a7272441d8a5084db09cc1364489882612fc24448af96fe250c31448a58836126a451c26d162a1482440c9cb0826112206dc0db171e2c2c513861c81ab26fc07480f30bca194406a487b8aca02e45bd469d85a21a7243bcba90e92) (ReplayFast.packedGroup 6 0xd443f5828f053e35cc1c283f3064e0f6c6f284a5093e23ec6d983ad13c9083e6a58b470dca307c061896118be061c5fa8b91146a0aa469a852f184e2f945e8861d13862704338887710ae1d5c4de89c7008e10644e28cf9137e157406c846f051e0a7c23b89bf137a270c4e38047083227144e0846f053e0a3c06c85e107f608d45f28c1f19f2317c1548d3517a2352c5a386e5018625845fa8b91184e1874338887710ae15745af8c3316f604ac4bc8187146a14bc58685851bca21b421688ef0f5a371417b85a70942234c110890311ee240447e8793116e33946d98dd50b660adc1078d3f0d162e143978a51097212ac1a8850f074a0e3a436c98510760774213850f134613d427384eb07a621b223bcd7316f22cfc1c283f314e61fac1ed8199064e379402a8a0e88df03642f083fb046a25e406f85210bda06843f5846f09ea2c341ed83d3072e1f0435f842d04b6169c4dc84770f790e5e29081a101be0774213850f072e09ac273827310db08dc3c5869e8f3b2a9412b84e88e6706844a8452583a2149233dc23517b22de2330c72f0e5a2ffc3bd8a7303322afc3998d5f1ac20ebc1d4889f15f602e4157461f9386104c2528933170a1ba206fc1a301be148220cc4191399049e3ab834d16be26fc528896316ca20940e8812706860ce220cc9cb0826238402384191382187c4e289bd118e179c02c89c711b6270c2bb89cb08261ee413e84a5170a24cc58f83828c3f271415489c1138e26f420c8047118e20d4015455d96be26fc5a389bd10861d546a98d3f0aba16ca015c9cb094a26fc20989c301b202ec1fd8327170a1a7c49981a303421fac4dc841f097212f4434867b09ea026c50983db07a6022c30f82d1011a1b3c28187a708be00ac150828f0dc62ab41d283f10a0e0e3a30fc9bf01b2272c440822b10da00aa2aec9590311106619489c5137a2f9402382a91a6a2d1c3728c1f0186258462f818717ea2e4451a852f1bca2f444e189c10ce2309c30e887710ae272c20984a519f2187c4c58b850aba35cc4e387b9083e1b8c6e281d10cc234fc2d9818908322d72330c9cb08ea36d420a8a5c8c3f10644df455d9396271c252893288df1f7449544199396104c5bc87eb08f10aa615489cc877b36e43ca8abd0e9a0cd44be846e855326f44e38047143626fc5f28b4716ba262c30f89c30aee0e7c3728c1f0186258462f818717ea2e4451a8cf9184e271461988910f7209f461e879d1a961d245058a690eea0aa44bc83bd106a179c19489c1158e04ac586870d03222c6c3d687d30fa20c9c3db84b1094a07ea1dec9c719f20aa44e189bd1122352c4df87b90aee278c48c839f18be2f946b9865b067e0f5c2f480dd01be2a9430189210aba0ef44dc886912de13a419489c117a219c425a841916ce1a3442185b30c261ea220cc9c30f7215dc25a8dc502d210646d98de512d10aa64e189bd1396104c25282a902960b3c3308bdf1576028431b4661971a196a107cb470c3a30cc60f8b7b138a33e44de86610686156c3098b510f2604f41074a65952a0ca44e0812b0f571c340c989f0808f273449a8047139913564d685f3161a13542cd4047938a011c3d589c3137a153c4e084af031e0c9a50dc33f14c90d2e1eb833f14360d2c4df4abf908629cc0cc872d0e62354c52187339b761e546e28abd0e65250e4c880088f57011c4e489c7067e03d450d89be8f3b2dec4a1862e8a27307c13f896f16f623442b24151948605445ce8db308ea20da0a8cdb90f2a2af40a887aa808f011c4e489cf03ba144a023c329008d1426539819914862e74284879f08ea1d346d9833502a21e72314c9c3138219c45e88be5168e33943304047938e011c55f89c1137a18a45618191158e2712561cd37168e1b9460f80c312c22fd462f8b91184e2f945e8861d13862704338887710ae33e44de8629137e262c5ae81890b6634fc4e4839f0de6061c51a852f0ef22b0c6a58d5316ca06644e38047157e27144df88db0bce37944e689c30a821ee44d78dc512de2464193805512c52b1e4df85e7138615dc586812b17be1ee458d88d5063e1704562c7b70e1a1eb43e84ac38c52270c4e389bd11222712314c62913912afe19489cd157d0ce667283388e2f270c4e38717137d2afe69b8b470dca307c061896117ea317c5c88c2717ca2f4430e89c3138219c443b885719f2282c4e483d71ae6061c51a852f008e271c4de89c518662afc07a89c8957f26fc4488b670f72352c2d98cef1b8a0e7c32d833f0eae34fc3a089190bd224846a9822f135e290c4b78de50a112af66e2879e92472d944b1470d961a1c32210cdc511f6258a1dfcdc5096d0d2e19f892282fb26f44df85770bce236c0be42f78256108213bca430a11054e13b815282fb26fc4de817d077d011e02389cc810327241a58080808f272c25289c909fe011c20982f68843108411d4abb9396129420989e31372124255bc79f0e652ace16389b8841f307c2b2820f03111b266198c3d138a2bf4364887692c31b944b0450994e606642848b9d0e9a376c3ce833486e334dc4e48a3506e11bf64e788490df90e764e789930739289e4e7899315b9283e6e288fb141d0dc642b852f06e10e764168640861f37241878ddd0f390dc66a5839f144d02164e48085073a0dc2557ca0b14d11fde3ba87f69533))))) (q (q (q (ReplayFast.packedGroup 6 0x6242d98d3f0de629cc0cc8164845b0aa402380df137a10644e389c501ba03642f08126841f0a7c11b41f98ab226020b2c0d907e61fd42628b7907b61fac290828f053e0152093c979138208d4533868313861a3411a80d912f22de43f585210542116c464881b11de1f4c4fd83270b0212c4252885c81bf270c02389c101ba35cc1548d35168e1b9460f80c312c22fd462f8b91184e2f945e8861d0ce221dc42b8187146a14bc67c8d4b0aba1d5c539819901ba03645bc87eb0a420a3c26283db07e60a7c3fa80559bca0c9c02a842081bb270420c89c3138a04ac02389bd138e08d400389790552231c4d289a9117e22c445d8b0d0b0a037410788b701be15dc3dc827d0c3e1c343d687d30db608cc093813b0c96158c54d8593045a1e841184127847e12b446a84b102d5037e4de89c3008e0aa420c89c1138e08d44e28b0d01ba25e44638007116222ec10788b7134a26a45328dc51a6a2d1c3728c1f018625845fa8c5f1722309c5f28bd10c3a19c443b8857030e28d42978d4b0eae04ac2c28de5117e33e45af855d18662dec3c985b31a7e354c093813b0ade158c11681f903ba037c150828f053e094c30f83271b66059424f84ab069a1e841d6895b1245037e51581d903b6036406f826910d22a3416f8191145213d420f8305093107e64e389c30ade04ec4de89c10ac608b43328de501b219c45e88b470dca030c4b08c5f030e2fd45c88a350a5e2f9413682a1051e0a7c30f8db302ca0a143d0826712b606443f587df09ea1db44ed83d306720a4c5288237084e0e0a093c9bd1386271c0238419138a27045328d4b055234d467c8c1f168e25846138be517a2187462f867110ee08d40038c3316be2dec4bc88c7116222ec10787930b6634fc6a986e501862fd45c888570aba2c3406e8dc51bca061c51a852f12de07e40ee81db024e36cc20980bb04ad07e620c89c1137a270c02382a9138e08d44e28b0d01ba25e44638007116222ec107823f0d0628644b78a651a9634d467c8c1f168e25846138be517a2187462f867110ee30cc5af8b7b0f2616cc69f8d530dca030c5fa8b9110ae15746e28187146a14bc3ab83fb025616146f281f905420a3c14f88c903220c9c25884a5093e12ac6d98981074a18a452885a709420d4437d41f998be307c3148b190332379406c826b04ca1984139827b0fd613d41e98397084236cc20984a5017611b434f89b909721e2c16083a50a0e13dc0fc848682d706441934165937a158c4e3856f12f205940b586270b4e216c35386630f5a1b6c4978bf684db27044de82650bf606440b84257937211e2107cb4f11f2139206ec8c712f2293417b408f86862664550860d13fa09da003c9cd138a011c20c8979138e270c4de80071122023c22e870f0739023e4e389c3000e27144de804708322b8c154889114ca27040958979105a22144c98b79167e17843f5883b0f9a161c477872b0eee22dc40d876f0475001e1948c331a962714023841912f22d1c3728c1f0186258462f818717ea2e4451a82a91a6a14bc67c89c7184e2f944e189bd13822f44338812b0c3a21dc50588570eae083c2bb87b904fa37141c78b6719de16cc3a08d3f1aa611bc6b98a7303320abc41d800703221ab4538881b064e26c435f861f0fa612c424f84ab03ba109c28789a30f061b6c0fd857f0d16139c11486bd0d7612f4594858f0c4e17a40534007983e271c67c804718be0aa469a8419138a352c61989c117a2083c4de89c3168e1b94061896117ea2e446138be50c3a19c443b8857030e28d429787571b8a0e3c5b385b31a7e354c5058cef0e8204ac13e846f1ae629cc0cc82af000e37943dc85771192023c2f48aa504ae1e744828479083e36cc4b78524811f27044e189c7041e15dc4e287b90fbe2324023841912f2307c67c8c5f055234d46a58c3317a226f45a386e5018625845fa8b91184e2f9430e867110ee215c0c38a350a5e1d5c6e2838f16ce16cc69f8d53141633bc3a0812b04fa11bc6b98a7303320abc41d8b5d12860cac2f084c5078a0f4c20383f90cce02842dd863101ce077428789a309ce037404780a70af503763dc85cd0b9e26bc4f587d5070e241a003c6611386271c20c89c1138a04ac02389bd041e09f42378d4b055234d467c8c1f168e25846138be517a2187462f867110ee30cc37280c317ea2e4442b8187146a14bc3ab8dc5071e2d9c2d98d3f1aa6282c677874116ba250c3dc8577065625e441d84770bd2241431880e703ba143c4d184e709d6001c14887df16520644136400783ba143c4d184eb09ce105406f8007002e06844a888a3097209cc59440078a1e2a9406e8603171a0b8c16883930f061b6c003847b097210ba23bc9791076270c095827d1bca11bc6b98dc50f72131429083c507b60f4c0c8840707f2199c1cb88c90b761f0441c85cd135e25bc23b457b846e0c9a047c0010fa626e40478580855f270c09589bd04fa37942378d730ce22f945b38b5d1b8a250c3dc898b0aee0cac5a388ef0b9a206c48288c90fbe33943098b510e5a2ffc5ce8ab70e6215ec157466187f217b2318c9c3025626f413e8de508de35cc4a187b9131615dc195897917ca2d1c3e08839103623243ef8ce50c262d4455f86610af718c42bd447783a209da237c83517b10e3e13e812b01b208d433d846f17b2) (q (ReplayFast.packedGroup 6 0x11761608a8c8843273c210865e861f29cc1cc819908ea36cc187442f8eea2a5a187cdb90f2a2af43a68dc5061d00be4e7824f005d034e4e784bf01a607a44e4842d085d116e4e7842f92f2285a06bca8d1029034e1ff84bf055a07a406980d7151910865428640868f0d1c53b441983360b041f9c4bf09be1ccc1cb43bf85ca00fa13dc96f13c9054667d827b1a7e1bcc52e8a73124e144c0a8801915150e665398199173a20da1cbc3f7107d0db65e889c104962cbc1b6880085af0b5c4df42a79a960e7c153439388ea36ca1c7c39f0de50e1e1cf8778870b26fc46c85bc86db1c1c3094363983e2f44619862f138a27044cb824286c32d1c5ae823110650d764de85e50f322a6a1adca4911d5094e4e5825308262732129c2530f92272a19bc7c908262732195c39507ae0f420a5c14b03b2050a040c9c9059e02020c4ccef0b66062212ec4fb067104965a3812482831f9c4e24125855e049460f8b4717a2036c61389c110ee09740a0870a84bb307c5a38bd101b6309c4e089bd055e097443b42cd8bca0b3216bc64b0c490b363d9822e8583271c266805105ad08ae4e584a504550abe60f8bd101b6309c4e080cf066e0aa657e8999183e21dc57e88d10e15021e4e4833f09fe021c166823c8523307c43b827b19da015213dc749113509de6a9801916dd09ce60f8ba9005509b6061862a81030f5c040425786ba0d6c1b6425393961cdc00340559a9634fc3a0805484671ca44ae4231968e21544de422d91aa204c37141f9873e07e44e44223983e0ebc1d481f910f5083e1968bba83f30d0c55089fc8313291404740478172170a003c007126a2732015c44b065d001e4e2802b138626f44e38891008e001c41683291382129c2a780d9031225e460c80f501b906264e689cb094a0c9c0d181a1024d03762f08a66805f25e43fd402b800e270c4e287b1139a26f44e380470056039c1a88ad5005e15dc213850f0d721054194891903ba272c4e08c190a2e129c55a854f12ae2e94482823f0faa0372017c9bd139a00ac00389c3138a26fc5d2854f138212bc4e6818f064d00ae02389bd138a00bc13e80070bca262c4e189c70aee00ac6e28d4b0f62379460f8b4712c2309c37280c317ea18ac5f2832913822f4460c86710f321aac2538ab50a9e18745d481d11356269c6b9834b1a6a06244de89c30d562ad44d389ab138e15dc3d887df0a9e17944bc89cd094a24cc20e861f064e1efc2f087eb00b22de41e288b7080e199c4f582250e9e1cec1cc8906831336cc0c489c112f2273406c8b79070a08d42f087eb074e0c9c11f84b10faa176c1c387830a1612b43b787ac83132d7448283630a7e25bc1978365146a0622017c9bd138e011c00389bf07f600ac6e28d4b139a271467c8c1f168e258461386e501862fd43158be513860ca406c8a1b13822f4460c8d350ce2129c2a7861d03a22ea46b98b79070a1f741f987eb07b60c9c252849f05fe36cc6728d0f0eb61d9c297877503f237944e68245178e1dac597884312d223ec493802f105507e614f85ec83c3176c285402b937a001c01585e51386271c2bb89cd1396104c02380bb094a271439387b1064e24cc35c836103c21efc4d689ab134e1074470834b13721fac12f85e10ce627045bc84070cce11fc3ef89eb044a1fc43a7873b120e1a944b986d90116088c2da41898a5e1fda015c9bf139a272c20989bd138e011c4e280d9046a286c47085e1005627020b2c1e900b504fe531813e827317cc4d6859a824f02ec49540df8b6634fa047cd4b0e821d5c4b44007939a0ca400340559aa62a4a003c419168e1b9460f80c312c2317c0c38bf5172228d41548d350a5e33e44e38c2717ca270c4de89c117a219c430e88771416215c02a89bf16ba15dc4c5818919de16cc69f89c511221ee46a587411b8a1d5c6a98007027604e409e88930dea1edc30f8de51ae636cc5398ce5069a1c745a8879f0e5a2ffc25b8db90e6237241d78ddd0c1a11c2003c9c7138201544df89c5138626f4023827d0f721064095857712f20aa400381910d5a29c440d832713621eb430f87d309621e0c256822f01be069a003c2a91a6a33e44de89c7008e10644e08c1f168e25846138be517a2187462f89c30ce221dc02a89bf13162d740c485b31a7e27144488d4b1aa61b940618bf51722215c0c38a350a5e1d5c6e28a0b19de1d043dc8007158e23246b981d114e6290c0cc8b9d1bca0efc398872d024e25e42ad8a19011e1f5407381dd12ae143c38c80dc824f0ce461940df8bd2178206ec78304521b6a02ac2a91a6a2d1c3728c1f018625845fa8c5f1722309c5f28bd10c3a270c4e0867110ee215c67c8a0b137a271c0238419030e28d429789c501ba35cc06f85770f72371402a88930dea187c6d98ce519da340c5c38d3f024e18cc3bc86f3081229cc0b241279bca33b406c83f31ae623b43a087f516f225a43f58dd31baa14841938481051e083a02ac9c101b201542f0812680ab09f44e187b90aee03641f98d730256352c3fa84c516f21d5c1ed87eb0a420a3c14f80550d1a1a0c37888d510c6187c3568a4f03f101560e8884314e6066402a40df9386011c4e089bd01ba35cc1548d35168e1b9460f80c312c22fd462f8b91184e2f945e8861d0ce221dc42b8187146a14bc67c8b5f01be18cc3bc822d0cca) (ReplayFast.packedGroup 6 0x26f404089c4811f0ca44e04081939e1c9c55a827d06be1f62031c04b139e272403189ad181a0d2c4e3406380c627344e184131392278c04086df14fd018e4e689c3033613046f28db31a6e27244de89bf13162d745a386e517ce2594377804b006a307c5fa862b1b8a0f5c19f8329052a27045e881d30a72168418a895302c6033c0ba89c719f20f2c56f893707f209145e38365146a14bc4e289c907ae0b241cf8d37137a26fc2f2898b16ba094c6a589cf168e1c9c55a82cd05ae1acc358896f063e33943e1876b132a2bec05c8b2f05f22cac2174051939a066c18a835a8097270c0258aa31399012e02583291381012e4e6804b18be2d1c37289c317ce2594377815b183e2fd45c88187184e2d7411889bd137e262c0e1876502a633e40478c5f168e1b944e18be712ca1bbc0ad8c1f17ea2e446138b5d046226f44df898b0386282c0e28db300a2066c3928063098235cc6e28de5094620542558aa504ca13141b1829d07a623ec0c441638cb6278c30141539386066c260804b07e6128c39984df001a0044191405593920cfc1eb819b038a196c4f182950e4a0f3c5528c1d0c060fbc1fc8c0b093e058c3eb80e308ce0dcc231869c809727344de89bf0bce012c4638059139e20d40ad825312f2014462f8b470dca270c5f389650dde307c5fa8b91030e309c5ae82311316070c3b28d4b1b8a13040cd81c500c603443928db317a2379425185a10956271461983630f8233bc45887a502a6130425184ab033616846f281c51b6626f42f388c700b2352c6e2832d07ee0ad426f83ad0a62266c1428d35153614bc4b7877500aa2e1c672862282a720544b389c719f22a9416b85b304ca25bc3e28741053a1d5c1a683ad12c6015458c8d3507ae0cfc49b824506721c1c4fa404b939a317c5a386e513862f9c4b286ef02b6307c5fa8b91184e2d7411889bd137e262c0e1804b19f2282c0c387651a6e14bc6a589c9073e1dd419f83d700a237140cd81c5052a1c946d980631bca2054552836304ca24dc67785b3053a23ec02a406382a612bc60e404b9386014402589cc80a3014419489c0809727241eb82c913360fdc15a84cd05ca066c4f18295154a30743928603093e05145ca80e31366012c283806280a326f44df898b17ce08c45ae8c5f168e1b944e189650dde056c60f8bf51722061c6138c33187a0aa43b28051011e083c3d2832906c633ba028c9c3031a0142047ccf9155d014662f8b470dca270c5f389650dde056c60f8bf5172208c46138c33187a0aa45ae89bd137e262c194836319de1e945e88db3138a094c6a58dc5077a35cc12e83bd1ae608040ad8c5f168e1b944e18be712ca1bbc60f8bf5172208c46138c33187a0aa45ae89bd137e262c194836319de1e945e88db304a6352c6e282e5099a2aa41fb8d35056a1fa43ab8051069e1bdc1e78bf107a60f6c1f4805904a2378c047827f0b92183412283af05ea210c4f782be84bb33e42d987c50e821d5c6f2808f0332374c6ea827f0926120c492825c811f352c3ab8969011e210c4f783af075207e405c82f484a30d3c1288a2880a30fdc0ed81d910d2180c02884c5060229aa1dec15b04a6273c100897918be2d1c37289c317ce25943778c1f17ea2e441188c27186630f41548b5d137a26fc4c5832906c633bc3d28bd11b6627140ed81d903be352c6e285e7106a231c4e68de503a6205431f80590982066c22e8429154a2a3403788b105ae0114412896f16da0c8c67c85b30f8a10bc6a083390e0e27d2191c2e507ee29ac0288303064508060ad8c5f168e1b944e18be712ca1bbc60f8bf5172208c46138c33187a0aa45ae89bd137e262c194836319de1e946d981d91a96272469b839f07ae0cfc3f4877506c20d3410089c9073e34dc0ad8c5f168e1b944e18be712ca1bbc60f8bf5172208c46138c33187a0aa467787a5138a076c0ec89bf04a637144de85e7139a379440a819b08ba278c5528a8d11b60b5c583804519f2249c23b42019ae62aa41e38a7319f2180c2d989e315ea378c1de415b9386056c4e5818d939a13040cd8413091d056e4e789c3139a13040cd8315091e10a4238848108e227344e184c10336123c214831501a20d6c4e6848f0852104c24389bf03be26f42d889cf12f61e8c34381c905e21a240ed89c50ec21cfc39c818d0ab2080454d856302b617a45a084b2890f0ca44e04481907a12044de85b1139a270c260819b01a225ec3d18687138a1c542ea847b05e1120619489c088f727342478413137a2a942f085590966158c100447188e2273c4e18329138227244e684c10336123c20980d1154a0f5c19f86a10b42156456f80a709561b441fc82d101c60dca238c9cf138627340cd80d1098211ea1b6c9bd137e262c5ae89c10d0e1e8c69b89c9139e25ec5a385d505ae0db44b7847088f727244e6848f08260ca41eb89c10ab21b44168836a856b0a7428a82b486e30a7433042bf857e06621b5c1f503e60daa187c9c9073e352c69b877d0a5e1dd467c8dc519da092c1b88d0306c2374c6ea8883061e12144d089de88ef16cc02a4393939e104c3e3884713950666539819907250e664e7897b0f5a10321c9c3bd07260e6223ac9bf0f7216ec117851b17e111c64b483619a960e7c42142af97ce270c4de89bf13160d820e1ca2103860aba237c68f0a79))) (q (ReplayFast.packedGroup 6 0xbe43b2852f007e26fc1fb8bf3097e1ccc21589cf0652270409589bd04fa25e4048842d154a17843c887c1014e26fc3dc827d12f2179c58e870d134a26a40cc864d0c9e1f4c13086da814f0e5c12c81a3047616142ac87d30db607ec0d38229095a163c45b85630b26202440386dc812312fc39983f7137e1ee419489c1137a207c2cf868b03461fac1168199033e0e5a01fccfb064200fc42b8a0b0eae06942168aa50f221f0404889bf0f7219c44e785e7116217d44d289a913d626bc62f8709104a33941484091872e13140d182ff064d016e4e38cf9000e28d4260819b038a0c5440a81d30b42128c29785591b6610a455284ab0bc205f46b984c505fe0c246878ce50ed62cbc3ab805b1ae6273c4e0812b137e09f41aa883913620f1423a881b0b9a1584203869905ae074413d405b80b6270412c86a3047616140da87d30a42069c60c84ac80b72a3416f886901220f1423a860d080e0fe44b488431abe35841d68899014e179402d8bbe82fb04ac4df89bd04fa25e441a85e711b605f4586870d05ae16143e984ac834b12fc39983f7103e167c3f582ff05fa2e341e8419f879e0c145c64199825626fc3dc827d106a179c5868325158902be25f873307ee0ca44e080af03361a6c25184df085214840da854b05fe0c0c1e8835314d505d64df804b02ea272c21589c70aee104c2528045137a16c401e89cf065202ec0e28491170a24cc4e081a10f46180c2f084b3138a15844bf85b10e2a1ee42d786e913620694361888682eb273c0ba8715138905d64e28045137e067c19489c10d0e26f44e788870f46379467c897f0b6200f469a804b1b8a05d42ea8d73033213040cd81d308f506664e08687137a273c443875f0f4625fc2ea8613137e16c41ac8c49168e1b9440286ef13162d745e88333145a33943388be50a6e1f6c3b58c33168e1b9440286ef0c5626f44df898b16ba2f441998a2d0eb61dc42978d4b165e1d5c4e086710a6e1bfc4da8ced1a062e1c69f87411aa60664521849303a22d4460c8c5f16cd067e4df80450096271425f89cf12fe26f42d8871504fa10ac0ba832913821e8c343812b0e660bc42ea8197085a2a9423d81a3072d065e4e086870d162f2c4b88980807b286c01e4189897e10144dc87330d42292411c804f005a0c0c2a5417582ea0ca44e0403d8312272c20981970312272c2528253137a26fc02288c70bce0c9c560803d13d9065e0b181a108f106260c4819f032e27120cfcaa9010213040034197808a26fc0c48329138226f44e788350bce25e4025827d0f7204ac03189c7000e15dc46d8b0d0e1a2c6c260819b038a1eb43e987d10ab207ec4794189808a012c4e289bf139e26f438a87b906522704343888702ea2aa404083d7067e271c26184c1079e15dc25a873b097505d634389cf0e2a26f4443875f02561e8c13e85b1118e179c2198a3f0ac2193c2c78a250f5a16244d289a910d61d7411489291305056e0288006808b011450d89c8808b27244e7804502b6271c0ba89ad069505d64e289cf008a012c4de89bf0bca29f419489c082b7018c4e44045938a056c4e580bb13920cfc1eb89bf009605d44e38577008a26f43dc89cd094a104c1938b85124224cc0d089b909a616bc301825b0b76149c1c1417582b610ac4e5415b938a27241eb89cd067e056c07089bd0652012c0228063000e339462f8b470dca25843778b5d137e262c4578a2d17222f944e0867117a2200467c8a0b138e24842bb839f1a9634dc31583650eca14bc3ba8de51b8a273c3dc871513d6134c326864f0b8206246b9808102c605d41b64189939e1c544d28b0d07321d3c267892f0969056e5a389bd137e262c0228be500960ca44e0867118be2d745e888011392018c0038ce50dca258437788af145a2e444e3862b06ca06240ad89c48313272403189c7139a37946b9808102c605d4187415b937e1ee42fc815a82eb293c0d084791b65056e4e787150dfa1c32031c9cd097e018a07acc1f16ba1b24092404581ea01144e240f5831a272a022c0f50096056c4e389bf137a27244e684c10102179c43380a10f7217e44e78a8303360c54068848f13c60f5c19f832911762a944e086a10b4224dc38684ab0fa21edc16486370a420a0411c8247008a0eda02ac9c902c6076402a415b9392133403140f5938a03d419489c081eb27244e684c1010203d402589cf139a066c26089c902b626f44df85e702561ee42bb85f9161a2c6c46d8541163a1c343d6831f0fa2230419487b7116e185c30d85590d061a5a0adc063138d03d60e289ca81032734399816280c727344f18733160d012e4e789c30096018c04089ad139a13040a9819f032e24ac16f82e308521b2c50683050d3d02064e1804b00c600d44e2808104a6273c39380f51399054e4e684c1064e0c542478429125619dc5728309098903d64e78979033608d41e0408f935a03d2040c06314362722031c9c3009600d460f89bd137e273c04089ad139a13043428bd113821e64031835d066e36cc0888cf9138e35cc6f285e504a637142518815069605d469a84c505fe0e9c6878ce512de30cc5a386e513862f9c4b286ef17ea18ac3ad87710a5e2d744de89bf1316033c6a582af065e1dac597875712d2210c1d783a903f202e44da85c3031102064e1804b006a094c03189bf011e) (q (ReplayFast.packedGroup 6 0x2734551803e80a30fec43a86c6807f00fc19489c0807f00f44de802d138e271444889c3007e018c0c689ca807f00b401e89bd138e271444889cd1386273c02a803d137a00b44e389c51122270c4e6819b139e0114260848f154a148414e84a313920a341d989bf11ba0a8447385a1052a0f5c0c68db3168e2d744c5803f0dca1bbc2dc862b18be2e441b28a351a6e14bc4e580d100a2026c42b838719f22f9c19483630b6634fc1c7834d183e37945e885c7186637144d289a9117e0e14405896f12c62d94397833f126e091c12282930aae0ce2031c03d139e20b44de802d138e22444e1899312f227340cd80d10d121ca40ef89bd1122270c4e6819b0982123c0c689bf04fa20b42e3899311ba15645528b0112ea1f8c47385730b7e2604341885880a3273c4c98153154a012a016c9c501ba00b44e68091005a0ca44e080510ce2273c4de8063168e1b945e880db0dde18ac07c89cd097e1ccc6f2803d0c66264c1968c5f1b8a26fc5ae8891062e262c13e85e319f607343d68a2d17662e4407a83650eca282c5dd810b015e2732085cbe5048623d43d487791476044a06ec42b139501464de80630bd200b419480f91382273c4e684bf085625e401e882d1326270c0e980510946066c34489bf09621ca43958b010bc626043418419137e25e441689bd11ba239c55480dc80c700b44e68091005a042c07c89cf007a018c08580f9015e2732031c82d137a25e44df827d0f72018c4428329138204ac4e684bf08560fdc0b18bf303221ab443e85590d062602085cb470dca00b41948bd101b61bbc4de80f9138210ac6d989cd1bca35cc4e78979007a20b4319899318be37144e18be703a61a6c028819b0c3a2ecc3448aa5137e2d7458081cd024a307c0ef8531131628b40c38285186621e41b18b9115360abc67787650f4a259c0318d3502161de467284090316054469f822f12de29720b1c9bd0f721634554822d110a213443e409b983e270c5a386e517ce25946138b5d0462070a037c12b152a1eaa016c9cf008a0ca44e08163025600f44de80f9152a231c4bc882d117622fc01680451176273c19489c102c604ac01e89bd01f22a544638979105a174411d87ad0fa61b7403188710b0900b64df816b07fe036445d89cd097e1ccc04d832b001a09640d1804f005a01bc11d830313e20c6a0b5c16b152a27c4386416b939a12fc4de82e51462045402b81a5143a10b411d85850fa621c436e4163939e01144e6803d01f226a44d28979105a264c4e181d30d3601440cd8689139a0ca44e089bf137a231c2f388d90b8e12fc2ac842b154a2c044fb880b0c7a19340318a670d0609840e04051939a1a6c214805082a7273c38a8c1081f3018c4e4408b8ae2082a022c03d139e0114416815304a625e4045800703a61f044e2408b808a273c0a9825312f200f40b1816b138a03644de89cd07fe2ccc4e184bf0e660ca44e089cf04a625e401e882d073a1f040ef872b085a105c35f859f095209642b0849f09560cac34c88850b0e282445b85690b2e0adc14285fb01ee2404150828f053e1e0c2c086e91116022c305821d042a287412080f9101e0c6c4ec8aad01f610420b5c329138200f40228153139e094c4bc8163138619c45f28c5f168e1b9460f80c317a2036c5fa8b91030e26f44df8b5d062e262c0928765048633bc3d2896719de26fc4e684bf0e6637944e78979007a20b43198dc5137a271411988910f8209f447a88ef0f5a1f142e685710ef21c0451d811282c7273c41681d30f8227120a9c03d008a27144e7897f0e2a0e72089cd731a821bcc284872f02c634d2022c9c914360112053c30b06261a041d18112808b27240228063138d026e161834680970d5442082ec808b26fc4e483d7007a273c19f804504a627340318007102a074c02a819b154a21042908adf03760de44e285ab06e61ff4168874a808b271401e89cf137a264c44889c3139a07140e985dd139500f601e89cc807f06744b0403d807a0114025803f138a26f406c85e1139e0bbc19483fb02a60ca44e089bd01b217844e782ef05ca12fc2158733139625e4048805b0f9604542ca8057034a0b7c2168429151a1f04434809b14962e0c45d88bf0116280c50e80a70b01054e0b583c50fd60c9c0a984a5000e010c4e5416b865227044de80d90bc20bbc1fd854f019e272c12984a5082602ec47f83270d3e26e422487eb0136115c22a8388819f0ca406c82ef00862a8c00340a78fa6131a048c0d9164a1f741a9818880b70ca44e0842b139604ac4de897901b217841778b0d0a9e161404881a30fd6029c214805b1519029e27a89bd0652270421589cb12f212fc39982e501b21784177859f060a1b2c02d87bc812312fc06c83fb064e14e4290849f095610a4147829f03120e941a983e080b721a412d809b1496297c386404392f227044de85b10e2a1e8c34382210baa221c45b875f0086158c2ec876902d500fe4e28b470dca05d460f80c300960ca44028bf504da26f44df898b16ba2f4419989c10ce20c5c13983651bca01144e7825312f200f469a8d4b1b8a09f4095805b168e1b940ba8c1f0186012c194880517ea09b44de89bf13162d745e88333138219c418b827306ca033c6f28045139e094c4bc803d1a6a352c6e282e5097e10ac1fb87331b662fcc0578be50a7e) (ReplayFast.packedGroup 6 0x194c16a404782a204ec0234059937e1c544c988d9073217f402c416b980e03b2093c07f024d059612d88db0aee01fc381881d0142179c2fe890b06621eb43e886570815058e34389c30b521ee409589810ae2157c46a823e80c31f542e980610db5057e2e3899310b100be46d8577114e04940c1802f1215013e027875882b727045e8895e82a7270c37a8534808f352c69a89c910861d5413b882480472dbc24a8023008d054669a824b111e34d44e488430eaa29040e8413f968a036a093c9b904cd04964df88db1745045625f83b481cb12fc172811481c7270c3dc88c8812320bc5f289c313822f443388b4501c9010e2b2804301e900d64e2815f139e038c4e489cd033600d413c80cd11d22aac2908be303e607640f781d3054206ac5538113138e13040e288150ab2305c2148803012201c207ac75501e9044e1ee80cd032a0b7c4ff41118de628443bd40e38652057c4e78035019a27340cd81d3038a2b7c1fc833f098227042ac86d105a2128c25585a107b22aac13c808903ea208c0718374821710b440a405596ba2f445a285a516ba26fc5bd86e100a903d65b280f481f3106c23c408b9a6a272467d8ce5111e2dbc6a98b650116209a07ac34d019f1c743c680af019e15e206fcafd1312036a005c7110015036e0df844b0e91034601180190499022e1118608805f00bc4e44059811626fa021cd53007f33e406f4007800e2712016cce50929001e003802d12322732003c007005a10544e5400781ea00b44e68427139225e4073803f137e26f4003888500861ee444889c7097e25144e084a904ae1a2c06880db0bd2163402c804481b726f444280d1137e1ee44e48b3b078a161c20388e5008903464df87b90bce016c1c28045938222dc0eb823e808700b44e68427138613043fc4007939a03d40168427139225e4073803f137e26f4287835101f2270c3dc8007097e251448682e5119a036c1fb89c101b20e245f9804510c61522003c03f137e27244e680f913861ee401683510a1e03d421389bd04fa039c4e380070aee1c5456681dd0e322704021812b0d0e0f7c06888871242130c269873b096903e6016842709821fe206cc0d9139103d649a89cc81bb06fc015403d8e4600f202cc05907ee0f7c1e740db807e26fc01689bd0bd2179c29440d98faa22643c140d382de05b2068c1e9032e272a067cddb0e8902be6ed8bd4814f37942d1409b97761d5a04bc7730ead023e297875681032dfc516407b863226f2038c7b7137d01be39989cc80c7219c4df405b93ee26fa02ac83300e10146008860080970d9451a40499722061c51a403f939a00b448c803f138e0b94202802d0a1e273421382d905b612fc44b89390b3e013c024848f022a0bf4036843b06ae01ea022c09702ed00fe016803f082a272a01fc9cd008a0364016870f1382077401f89c3084e27144e489bd174a17142f0806f00b6033a022c02d03ba00fc4e189cd084e271419489c1005a26f45d2854f0b8900fe4e6802d03360c3201ec46f047500be3e986cc805b273c016804b135a273402889c3098202044de802d007e26fc2f2805113860114129803d139204444e389c5078615cc017403f805a012c4e7808f137a00b44e789cd00a2270c51e89c10f3213040228253007a27244bc882d110a27144c9802f08b6093c01f85ef0ac21acc216817117b6079c3498a09047e240409f4051805a273c025803d137a01444df85e500aa27144068c0d138d01564de802d00a226fc2f289cf139a0114129803d139225e44168885138a2034017845b138e10e421684bf0b1e2f6c0b24051805a273c025808f005a273c02589ad008a094c01e89bd139225e441689c5142e00bc35b8051139a094c51e80d3000d01464e08c190f320142025c04b139e011412989c912f200f4016882d151e2712028c9c113921dbc2b086f107e2267c3c1404b938a0114129802d007a273c3238817009501164e68055008a014420984790342068c093405180c6270c4e78051139225fc4de85b1007a20b4016832913821e5c4e58687110a306426d89c480c7273c02889c9007a00b438d81d3144e2712028c02d00a2011404789ce80a3273402a8045139e00b438d803d137a01442f585ef03720e4c4e584790342068c093405180aa00b401e8817008a26f44e78051139a0ca44e0802d007a205c4de8797139e1c6c02587c7102a270c23489c480a3272441685b112fe014442f4055939e00b401e89cd137a1c6c37c8815159a270c4e0854f138901164e289bd007a273402a803d005a30544e7897b137e171c4c989bd0a321e5c1948045139e205c02582ad0a66101c3d681d30b3101164e089c90d0e20b42d8835d008901564e58737094a271c4488a071385011644284da807f273c42288ef0a6500b6016803f008a2734003819b0982123c214815a808b27144e68063139e01542528413170a00b44e38933031a01144bf89bd0b6200f4416803f01b20ca44e0841f0136286c01f409b812217841fa40918e2a1d7c446404580c6015401f80d9137a0ca44e087a3005a271c022803d13920f5c16789cd094a104c185832712662e140d181a1074222a445d88bf030a029a031c055031a270a02ac9cb139e00fc06c89bd005a27144e680551386018c048803f01b22142048c5e1019d018e42889c880ab)))) (q (q (ReplayFast.packedGroup 6 0xf2c2bb80d115fa317c36b8aa681a326fc625873f0662134c4fc80410cba2db2015c0070016307c0118b5d0efe030c1ec833f019a26fc1e58c33065227045e8810117ea20645c88bc7065e317c625834313322a84468873f0e162184015862f168a2d242688be6810b307c3bf80c3105e2fd45f289c313822f443388b4501b9008e19f83d90fc900664c989c9000e27340e78d3710ae0d8467c833f07b202241cf80cd04f200d46a58dc519ca018420182c913c62b7c4aa829500621df444789bf139636cc49b83f910220d34094832917a227044c989c9139a001c0668adf07f2101c00584031b66272c19f806116ba26fc14a895513c60f6416480891a6e09e460f80351b8a343c19d80191126053c06889270b6e033c15380231a1e272419f89cd00c226fc066895507b2022413c819b09821a84218830305fa03a404285e7045e2bea011c9c317ca1ee42bb802313920c0c17e80e901e60dcc2f3839b1401008e1938191034606840718079186601c45a4802282532dbc6a980f51ba6375444188fb124a121409489bf019a255413c819b034606844e180790f7208f403889d0825310c403889f9137604a4567418b806a10b42098a9c831314e429d85f51395061e4e48a99010d05d649781508073270425780390351047e4e584ff059e1e9c33740ad8c76047a01ac0351386150c0cd89cc806b25244a0894d107600d40ba89c7000e077413c8415139606243d88329030e02b20c4c00702ea271c0668035139a272c4a48941129a20ec0f5826b13820a8409580ac830f04ac4e040ad819a0f742268b430bf2149a01ac9cd000e03340ee89491282253441d800707ba0f441fc8937084e14140c38a79000e0f745a189bf02ea271c4a48941129a20ec1e58955129e14744db87b90136109c4e4891d0a0a0f441fc89371322263405685ff0d7200d42a687630b5a24bc10140ad84f225545a189bf07da109c1ee813104d606440d181a1010205b426189d90d3e02b422880ef060e1ef20c3c9c30982066c24d8ba1046d05f62a28a9082eb2e6c003416593920f642a8415b97ca056c4e14163963a271a053c0a70a5a0cd2023c88f1a96011a0abcb71065a2dba040c9c7138615dc570406187ba13d201ac9c3137e1ed438b400b939a002c25f806f00c205d40058737001627344df84bf00de055c2148081064e156401a84af1381018649a89cc806b272c00581cf13920fdc4e2803513861a1c0958aa7179216a403082de8103002c4e680cd0101055e00589cd019a207c040c3dd0c71002e194800b019a2552005c1631382271401a89c70102129c4e186ab001627342138b4302ae05f42e2825f09d1058e4e68919001502064e68935001604c40b180350322002c4e289c1138e033404088c905421092040c00b010227340c8842702ad058e00583510ca9055e00589c901ce25fc4e089c7138a2734066803513860f745a18b53137e101c3dc809b02ae255c4a68415138e270c4a189c10aee1ee43ef85a912fe272c09586870f5a23bc29385fd122e29842b388c10cfa08fc46181670d2a19e420741578b52271c4e185770f72273422c852715c2130c33e8b05182e1b444e5823f0fa6159a04dc9bf0aee049445588648103273448c800b819a25544e089c5006a002c4e187b1139e1c544e689ad0fde181c30288b90e7a1f1c4e58479001600d44e189cf1382275c4df802f139901fe03f8ab2805f0f740b8400b939a002c2098479001627343f581a1006a270c0c889c5139e1c544e380cd07ba113425280bb179213d449989b9080e26fc12d87b90aee1d0c29387170daa2b8448588ab117e22e41028183114e082403e86cf0506114c4e9400b819a2734005802f07ba1c7c13c8269153e078c0f98759006603ec079406184b2260202cc9cb11de1d42017c3dd02e1002e4e789cb12f627043438c5f138a27340668035032a055c4e589cf1382072401a8be517a20ac44e1867109da1c445ae8b450102002c5c88365146a271c4df8577138a1ee44bd8687025636cc6e2871519f218d44e681910fd6038c3ef802f006a271c4e189bf138227143dc819101c627340d081a31396273c09580cd055627742fc819313c626e40ed8164805f34d40c485f9032600bc1ee8ce500b22b843098c330ed6352c4988b2f0122026c57e888f16de354c03088ef0ace07444b780f480c326fc4e388db139e272c09587b90bf2064c4c2840d00c203844d2898d030d055e19384b102c6270c4df87b9139604ac4e382ab067e20c42fc819302de26040718123122e055c2b381250e2e08fc0c584e882c7058c4aa4195806a270c4e089c7137e27143dc89cf139625ec34389cd019a27241ec84c50bf2278c0ca8035138627044e589cf138a26fc3dc89c70bf227344f1812b032603341558191034626e4071886902c9065619384b1155621a41b5825905a21eb42bf4163939607244e389c3137e15dc3dc897b0d0e04ac2fc819311b600bc0b7898115c2245c2748163031710b40304189819a25520c3c151163905961ec8577019a207445c8164830b1a242068355106105f64e389c30d5626fc0f685ff0ffe1ff445d831c82ef271c4e189bf0aee1ed44e486ab06fa07b445b87d5161d03e607c89cc82eb132c02782de82e31fac27a416f8d5a1aa44c0416d939a127c25c869e82a3) (q (ReplayFast.packedGroup 6 0x1082036c50309fe190451b89ca80cb002c003405381ee29b2023c249028100de04c8036806b02fc09340318202270c5f28671027d00a604f80a50439009e01480270032271c04a8035000e29d40e789c9104225e431f4029939627344c9851d0032271c1fb84bf08263014172846b00ca00a451840278032271c4c983f705ca14744e684bf146201b400c89c7000e03340548007004e26b400589930032271c4e681cf1a6a307c05189bf1322269445f8a3100ae22c44f58709097e01bc62f8b5d19f600d46a58dc50a3a00a416f8db30582014c6728c3317ca1cfc018832d0652056c0488c4b0ee22f4404289b5168a215c023808f069a022c06740a987ba27fa036c9cb08263014235802900c9009e4e68019138e0fdc003851d11be0d4c1a780a9004e032c49d806d103d02a64aa80068053147c20980291275028e4e680a90a3a264c00c89c705ca028c1fb84bf14621654546888908d601940148538815314744c98019138e0b9405189cd097e30142ca8a8c812b02544e640a386a62e0a04ac51d132600644e3842d022a301449d84bf05ca0fdc51880650a7200a6036802905bd021e05f811680ab03344e483d90989010e11d890b16ad010643482e8806f028c109402b823a0f94079402383b22c8200cc007154e00dc00c803514ea20d4020802b112a008a020c041004500ae4e684bf000e002c13c851d0a0624f44bc818b1396207c08a869f03461fac21e843f145226e443488ce8047006441a80370056270c19489c10046273400380cd04f200d44c8898d0a3a010c4e58979130a22fc4d288a9116222ec02a89c3032200bc4df80630f7215dc071874f163a1f7c17581e102a101565198aab0a420c9c0ec84b10956127c02a812b12f2001c1ee8835019a09e44c9851d07f60184147829f05be09643ac803301f6040c08b80ef14ae1614046896d074a0c443e9838b05ee285450f4055937e018c2fc8b1d00aa15dc3a7881b02de12d43e8868302e9015646489c300c6049458e874f14a60bac0f0823e8087273400383dd138603340058279050e104c23c84a5017606440d181a10fd600bc4998adb179227844348937137e01f452582a102b219641c0816901520412020c019106a00dc01589c3065227044e68035000e29d435584ef135a272c0c58479005e12944998b62806f10b401b8479000e2a9c4e687eb032200dc49f894b0056270c0118007019a10ac1ee802f094a02ec1e88933137e26e420387430f72096c04d8527010100de4e68007006e26fc0178007154e001c13c80cd0056270c4e68a33006e26fc4e588ef065227040958947085a006401a8a7507ba123c38f832709d212f42558041144a206c29382590aea1ba40f18a0508d21b143f94041800e26fc1ee871f019a09e40208bad0c0a078c2908759006603ec0754041800e26fc0308353138610b427483dd0e3e09e40668a3307f6252c53a859d008212d402b856f0eb2025416f886903c6051425384d5047e0cf43164041800e0f7406682790a3a05a43a784890c7626744018a5510d205141d88297057900de4e588ef0056270c19489c1025624fc4a58947085a008c00c89cd000e033413c80351322263453a87b90aee0f744aa88db121600dc06689551396270c0c8802f08fa17e404d8b1b0e9e289446082eb02ce043a01bc4e9096a1d3c01b87ad10a602b201bc8db138615dc3ff86ad11821f7c3d7840080572734260819b0032001c40a8429005600644e684c1033614ec4e58db3102a10a4216806f064e001c0058c3313260dc460f832917a20ac406180231a6a033413c80351a9637144c88aa70312261462f8aa3114609d445f89a5116226fc5ae82a102022fd45c88113095616843ac8049075a015c0da81af0576204451c8be717f21c2439f8b4501b6312c5bd8857008500ae0f18189154d008e194800707b20cfc4e680cd004626fc1e58089003209e401a802b1386066c26089e312aa06340e98189139626140f188a3117e1d6448d8033178a0aea015c9c1000e273400c802b014218dc01189bf0b821d3c3dc83d9011203344f18adf12aa26e441a8327096212944e5812b0a4e00dc48e85d10e1a179c4a389810fa21a0c23f4037939a26e400380cd04f226744018a8d03c601bc35c82e68057001c01189bf0aee1ee41ec833f019a0f2c0448279006a11f4269804112aa03842fc88350bfa062c35f811e8033001c066800b04f2307c4e4808907b20cfc01189bf16ba0f2c0158019006e270c5f2882f0f7215dc068832913822f443388b45037e26d4619815a806f0ca4003800b04f203344e689c9004626fc0cd843118660dc4015801907b20cfc5ae8089183e26444c689c117a2040440c8037000e002c60f89cd1866147453a89931392008c5ae8bd1020220644e08279019a26fc0cd8431005600641ec833f079602242bb80d115fa26d462f86ab01ba02842e0838d07c6272c095805502722a9a02ac3d9019a149c5e8800b011209e460f8b4900f618bc5ac85b711de1f444248aa6806f2f9c5a280df18be00dc5ae8bd1168a27044e4833f07b2022460f8b7b00aa2fe45fd846508c2072c5a481c70846021c1b789cb09fa13e44ec828b07aa155c4d688cb02f100de4da8c4b13322a8439f803701a903764e4802b0032001c13c80cd01120f64011833f137e) (ReplayFast.packedGroup 6 0x5b433f408193921afc2fe802f137d018649a83dd1396020400489c50e2a022439381df15561fac0018279004e05ec45c88bf00c226fc2fe80230f5a027c35f82190c86140c4ca809d15dd02064e280090e4e077c55587eb0006272c0bd88b9117e272435f80610bfa26fa011c2890bce09e44dd40098012000c4e780271389002600488b9117e002c001865f084210b44e584790346008a004c9c5117e000c4e788b90c8225dc4b9865f0196032419489c1085a272c25289c3117a22fc4598b850d3e130c39b89c70012272c23c83dd02e100264df857700121ee404087df030606cc32985bb114e177a065c8b9117e000c21040c9917222fc0cd80c91396108448f85ff168626fa064c0f9094a273c1d5865e81771cbc17040b987f6243a04dc9cb18061e9c04d40b7937e271c2bb88db11ae1b541068172815f271c25f83be815b03cc32880e8815309e42208443058a21a44678238814f27140ec89c90112066c13c83e7077221a42c587bb0da6246c01989bf00ae24442f380f30ca227aa036c06d12590106003883506aa113200cc0a90082001c4e68aa70006273c4d68019015a029c06b40ad938619c419489c08033001c0098018815327340c7819b109e270a053c00717f2032436981af0a41028e3c289ce808301044e186710652270204fc7ad036d010602089cc804709e44e480230e4101a646e87e08083119402089c908c2108c003808903360f9c1a08069138a0c5455383e7011209e4014858b0f76246c0198759137e179c0798057122204b2034c0411392001c1f382c901710106003806900820d542264041819a27140018041085a2052034c09f000601a204fc003139d01a60348bf9106a09e40cd80cd145e2ae44e2809f036210b4247409b894a117a022c027008901a60ef8835138a009c21083e31395012e39380270c8101162638640804702240114041939e009c32f809f17c100a62c583450081006600680151561000e4e680070016077413c80cd008a006400380031736271a00cc9c9069213cc1ec8a23011215144fc816500d202da001c4151396006400180bb000e032c01489c301460d4400581dd084e0ddc113821f01ce026c309896f1b8a143c27184eb1a6a14140e88d4b1b66307c5ae877f018620bc5fa8be5008a2d2431580cd17362d4c5d58cf907f22b340b689c117a2021409b867100960be4408885710860d343cd80a7138619c409b800b048a2f9460f8b5d0b8630ca053c03f1aa62d9438e80af014e375c43f83670e5a33945a8409b937e03341ee844d0796026a00cc4271396001c01480cb138a02a44e0837b0e6a063c4e1868d03ba0d441bb80bb137e15dc10f87270032079437581fd03ee125c32240a38052270c00180cb03ba02ec0518351137e23742bb89c50b8e109c26c88730b962164073821e8147271405d89bf11ba272c0038029138615dc00180cb03ba20343c3842702621cd40d081a3032227041fe88d506ee089c10f80e702be026c553402986a2001c4e28279019a077455c829d051a066c2268029000e03341a88bab07da09e40ee8ab9051a066c38c84a506d22292014c0a31395000e02280ad06a2001c06680030052271413c81dd15720a74146819b014625ac4e540ad86a2001c0058279019a272427983d902f900a655380068007001c4e18003015a270402280bb137e04ec09e80290cae09e40668712805302ec4df89c30ad6032c0018007032204c43c482fb019a02b44e0852b0a8e271a001c0bb137e270c2b5800301960ca44e086f502a61bb42618169084e14e421381a103460ff4003800b03ba09e4066849d0a1e21bc05a89b9008201f4014823c8197001c0ee8279019a02ec4df82a101aa2ae44e14045800e033405d89bf008a04ec09e80d9138e15b429580db0196066c06a89c28197032c02280bb137e03644e3856d027a04ec00380db0b22066c06889c281b7001c06680bb137e04c4218898681b32e6c00340d18c1e179409887350322165a022c045019710544e54045808a270c48c83511392001c4e28279019a077455c829d051a066c22680a387ba247c5d580a309ba17d428240a38b42028a022c0451382063c2578326808b0d440ee821f008a27142a780d0808b001c09881a103460ff448f8735017626fc06680d5084e02b448c80cb02aa143c4e4897901ce034402289c9118e26fc2f380d9110a0884486861502c5011645b80450952271c2bb83ba81ab0a843da842481a32a9c00340cb81a20d4405d89bf0c92001c0658b9b138d034600380cd017626fc0688b9b000d034629589c6819726fc34885e7089902ee5a18006815b064435581308153232425381910261029626185388147276411b8aca813f273c013837e812704d411b4091834207640488aaa80932fd402440918126027c4e380cd034202440ec8013001e2a344e489cf04de09e42188271091e302c18a84790986270c35585770572050c07b80590bee028c08489c5012a29ba051c9c9139e25e455389c7138615dc35586e911b605dc112815c813f068425f89508133273c4bc89b1150d02564e78727004e20d44d684208127273c4e489bf113a25e404989cf0e4e2712049c9c5004e19044d68aa681232704257814880e7024c039821a808f002c13c8089029a13fc4f3821303be011a045c7ad1096))) (q (ReplayFast.packedGroup 6 0x1c02e8025034605fc1ee801d010e08f202ec759000d0166027800680a7000c4e280270206026403681008097001c13c81d90342099a020c00703be041406b403d800e02fc00bc00701722722009c0070026005c0ec80d68073001c05f829f0a4100a60ef80a2800700a400189c8806f2a9c0034029939a001c066802906aa0bb2014c0070052271c040807f117222d445683291382008c4e1881b000e271c01189c30112033413c89c5143626fc03180db01421a4438b8637015a130c03786688053073c003402196b6001a002c007139a03fc01089c30052272c02c805d00a6271401387b1012a045c13c811d13920d5403f808101121ad401b82590c0e1ffc59a80050f1e02fc06e803b0c4200ac07880e9151a04641d8811b07d6108c48a82dd07f614542838391052e1e2c3084037800e00a44e5805901fe2714013811d00fe00844e180810d6a035413c87b100ba273404f808b0212140c01e86750d1e270407b86eb03020bac041852300710016003802113861adc303805d0ffe2cd401d8279137e00dc46d861900d6001404483d901d10016003805d137e236c01089c300b203fc03586b70c0e1ffc59a80370c3204340918b130f6a00ec13c85750242014c01489cb139201e41ee811d06520314025851d138200140b4804080a7035400380590052272c01089c301fe017c03c807f0102272435a8089138a009c3d8827900ce181c053810b0cea1a3c496805280cf001c02e80590052272c02f80810042270c03f86b5138a1ec403c89c901fe1e3c0668329138203240848193166a00ec2be405f8052272c02c80ff023a009c4e2405d800e271c0e789c700b200a44e580ff139a272403c810304c6001c1ee86390229016608289c4800b001c1be80211386273400288b7086a02c405980b5062200cc546404b81ce001a020c9c30f6a1aac175848d0d821b1402c855280530ca4003805d008200844e189c101fe271403c804b0a0610740658279139a104c08f800707ba00a202ec0070042270c4e080f901fe271402080790096140c20e80cb04f22734209811f00ba00dc25283dd15b20074073405d800e03fc4e6804100f2271c01089c507ee02bc16c8413097e1a7c172804b0a06035413c851f00de097c0d180d100ce017424e80d300bd039e09980e6823f010404a89c481f3001c00489cc8083100c0034021938a001c4e6804100420acc4e540418046271a010c007012a272401081cf138d0086003802313990076010801d13960b2c115402d805a215c07c40038006010204ac0030129012e001804a8117000c045409f8006027a048c003012102660018098808b000c02240278006009a02cc00300b2273a03bc00300ed03d600180f4819f000c067411d80061082065c0030195045e0018c14822b000c222411380061afa064c0030191044600187c08183000c060410f80062612051c0030145029e00180a6813b000c04e410b8006304a04dc00301350426001850c8103000c040407f800601fa082c003091501ee001807a80f3000c03c406d800601b2081c00315110406001868881ff000c38240e581ca271a07cc111071e2722068c14d0b06085a056c3dd006602b2047c08f15ae0842063c08907ce03ca062c07d018e03a201ac279006901de52c88dd01a1011e07c8047139d0056062801500ed03e613c800b0a8903ae0c389bc81cf0a944de40e3867e132201ec6ab007902a600580a8813f009c04f89ce8087064c021408784f2021a070c2790359037e0ec814681bb076c509403f82ae00fa06dc7b9105210c206cc40711620f2206bc9b91555002e005800681ab002c00340418082273a025c04b139d022e04589ce808b01144e74027804e273a068c15f139d032e2a789ce819304ac4e740c1952a273a053c9f3139d02763f689ce81370a8c4e740819092273a03fc84b139d01ee39589ce80f320d44e7406d91e2273a032c9bf138a16ec3e786e680c3270c4e2868d173d00de4df87b5163900be4e189bf0aee1ee42fc84b50d1e064a014ca5b0135008e4e28003126a066c011802700522aac0ef802f004e25e4085840c805f272419f81df019a2724017842d102900be0c28503014d00a649a80290336008c01380650652270439389ad012a108413c89c9019a0d5445a884910960f6404486af0fb201ec5ac812109e204ac03681690cd627a401b84c104aa06f2014c9bf00462d0c4df8aa301820fec04a890f1391008e1f189ca801300240ef89c500c2008c39384d68047018400481df1556068c0d0802f09fe01fc16389bf0052002c13c800903be2aac4e28003139e1ca44858001137201f44f48061082602042528022805f00240ef8aab138a000c4e78729005e26fc485800113720a2413c826b0542263c4e181a30322018445c88bd117e22ac459832913821fac03b80a1013a140c4e280090006273c394802f137e242c005827903be2aac00089b900fa27a40d181a100c2104c03c8081094a008a04ec7c1040e08240d381d5013a038c4ea88d4813b02740b088e2813b1cdc27240238046117a017c00903be00bc5554081938a000c00481df155605ec45c88bf01022714001800903be2aac0d081a3051209e41358061050e002c0bd88b9117e0f64044839509fe279c32c8437088614041ba86bf01fe17f42f889bf0816) (q (ReplayFast.packedGroup 6 0x2a9c00389c50006041406681df131e270c00b89bf0002352c2e380090e02018c02b8a308007001c00b89bf0002352c006800f000a272c4e285c7019a09e406d8003004e027400880070002352c00b89bf019a271406d85c7001624240048aa68017001c0008d4b002e26fc06689c501b6026c0b4809d001a00144e582870b8e000c0138013000e0024005401391be0f544e388590b9615dc20989c308ce066c2608371015611b2008c9c900aa02241ec81cf008e002402d851101d6271c2aa806900e1003e00388d911ba2282006c007001a0024553400d8002352c00b89bf0fd600144e5800d11ba003a006c0070002291c00289cb06a60cfc6a58017137e03344e280db069e010404d8169001a007c04e89c90b8e009c032890900ee271c25f8020801f271c25f853a801b001c00b89bf019a271406d80011a960d4c1a78041067e272446c805b0015001600380011a96005c4df80cd138a036c0018027000a00341a7833f06a601044e4811d098a0364004805b0015003600380050002352c0668017138a00340ef8105001e263c31c89c3138e203400484c4801b001c00b80011a9627140068007000a033400b89bf0002352c5f68011000e005c4df89c50002352c2e380cd01b6242400486548023002c0048654801b27240e789c7001a001c0048654801b20344e18023006d002e0038017137e03344e280db0002352c04e85c7004e019423e807713a900161ee80068003001c5538007002233e44e3800d002e26fc06689c501b6002c60f8b5d0efe030c00283290012008c62f801313822f4404289c3105e012401882df0aee17e40318b1d024a282c6e280a1002a2a3411c80011036235400c8007001a005c4df8011138e008c4e283291382001400982df0012270c03180a1002a2a3400d80cd01b617e411c800110361a7c5d58b1d02d21a3c437823b0086141c28a8b0d00760f7404980ee8033294c30982e319ca175c028888f139636cc4e48d35079a025c5b7896f03a2006200dc0070022271c00b89bf019a271406d80270986007401283290012008c4e089c3005e15dc00d4025954e001a00fc0070cda138400387eb05be02440a589ca803b001c2618011138e005c4df80cd138a036c0ef8105001e28bc0c889c302b215dc3a38aa7000e002451c4011800e004406683dd0c71004600381cf1392003c25f801f020614ec4e5400f800e27140ef8105155500360078025001e00744e2800d002201040d184bf003e040c29d89ca803b001c00789c5001a004402081a304b200745534025938e12fc010c9c5001a004402081a3003e040c29d89ca803f000c4e2802703fe040200ec007002e26fc06689c501b6009c1948009004627044e185770bf2014c4e58413014a00bc00dc061016d003e00389c50022003c00b89bf019a09e406d89c90112038c5f489c70012008c4e180ad1639005e0038aa70036271c00b842b1395005e003801b138e2734027801703b2008200bc0070036271c4e68017000a02fc13c826b051e0a7c00e84f909fa0b4c072401d800e273400d89c7009e0244010401b939a006c0d181a10041006e4e68025000e006c00e89cd017e00a4216806b000e02fc0028521002e273401083dd0eb203ec00f40259396104c53d401f800e09e412c8033004a00f4079401b800e005c2818005139a02fc0018279138a009c4e4808909f213f400d8521051e007c086812f00f6011408080a3085a123c3c5802b0066278c434401f800e005c00589c909fa13e400289cd003600e405f84ff13960074070804d13860f9c0448503000609e44e2801f03be028c039809f02222c3421680ed052e301c24e401f800e00744e6801b01c2001400b89c909fe272c02689c309fa13e41f380890a0602fc0018279138a009c080842d0216123c586816a803727244e681a30036278c434401b800a00d44e640199aa603d200bc007003a016400b89cd017e00642168413151a01744e54019800e273400e8067000e00144e680bf0096006412c80208033001c0028c5f001600745508c33183e273402f89cb009a0ca45e882b10f02206457e80bf009605b46d98dc500da12ac0108007000a317c005801d154230cc60f89cd009a2f94179829917221d4c1b2876517a2006c00f8acf002e02fc4898279003227140d180bd00661d6401480390a4233e408380fb02160a3c5af80c7075a056c69a856510ae2dc401f808f005a0d340678b650176354c19c8d4b01822d22036c007000a273405f804b064e068c010406b83b206840a240679382063c070405f800e00744e6814d08e6037c02f84a5089e02a40d1832680bf0074239814d088d01760d1802880b3001c005827903b6016200bc007017e005a02cc07d13d1007600e89cc8043001c05f83fb05be2a0200ec00707ba007401080590e3e21a202cc007000a05c45554035806a001a014c0070206000c13c89c5004e0404014810e809b001c05f819b0536148201ac9e3006900f60f880a2803b007400381a3017e1d6407e80fb007a0014537403d800e02fc29040258206000c4e28113025e011200ec007007a01644e389c5001a004402081a3017e000c13c802700ba015c0268025138628cc00e8103023a040421680a50a7201840038103000609e455383dd117622a445880f301de23140468074803b) (ReplayFast.packedGroup 0 0x9cd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000000000000000000004000080088024000860000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000000000000000000004000080088024000860000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000000000000000000004000080088024000860000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 59, 74, 77, 87, 91, 103, 122, 204, 230, 234] 0x44000001000000000000000000004000080088024000860000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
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
