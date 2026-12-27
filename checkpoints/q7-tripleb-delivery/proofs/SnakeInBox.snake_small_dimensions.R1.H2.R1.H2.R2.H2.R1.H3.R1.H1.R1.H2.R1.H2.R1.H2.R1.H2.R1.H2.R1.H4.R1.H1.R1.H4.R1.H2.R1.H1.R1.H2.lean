import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e23c4580f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb2d5e2ba)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd259d338)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xd219c32829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1288a0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xcad8e240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a228448889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2023fc60881)) (.fork (leaf 0x15623c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c828)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd9dac248)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x133836)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe2dbe37a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758723e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x14620c11803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f4768bd)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe7dc8250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (.fork (leaf 0x15629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb4d62234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac678cb)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f43d86d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1541a815)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x101dfc260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21bc3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbdd742e6)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7)) (.fork (leaf 0x19a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba354668c5)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021c436851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d439835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f841) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6704e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844f899) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1348b8)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x106a0b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc4581300)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123816)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x13225c4a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c668cb)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcbd9031e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x340580a012223846010) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130830)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5)) (.fork (leaf 0x19626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf3de0258)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e26c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10c611266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c437831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x19224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128649276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615428)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1a433863) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108a0f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10c145) (leaf 0xc658523e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ec35863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5d64234)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1328b4)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c71863)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c428831) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb9d6c236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc78881)) (.fork (leaf 0x11e23445883) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023c4778ed)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd8daa248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043c861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfb5ef25c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc35863) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb355f2bc)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x20220438841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc17827)) (.fork (leaf 0x114197) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe5dc4250)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023e470881)) (.fork (leaf 0x19623c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c8a8)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1942a835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12581a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1338b6)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758730c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x18620c21803)) (.fork (leaf 0x11318f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c63867)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11b806)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b414)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac738e3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc05792f0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x10e18d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615266)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10616f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb5563234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644a889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a62cc49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf55e3258)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x108175) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4781f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021c434851) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1922a444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd85a9248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3184b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x2022043e841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc4d82302)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb4561234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x123896)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac668cb)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1540e815)) (.fork (leaf 0x16625449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1308b0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10a16d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf45e1258)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ea1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ce12266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c436869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15226444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1942a845)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da39471865)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc758e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6604c)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xde1a433847) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d638c658ab)) (.fork (leaf 0x10c16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x12620c09803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb6565234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4246)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbf57723a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x19a2b44680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d82a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xd219c32849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc70881)) (.fork (leaf 0x13623445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd95ab248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10ae0e41a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2022043c841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd1d9c336)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f891) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a41534fef92ca0a127f6c96502913fae4b480969fd324cc7f3c73d10c13f964b680931fc70e8c0794fe187320dc27efc9710d2227f43474fdd8c561a3a7edc97908de3f6615182ee9faf1a4c30e86749fab17fc300898a9fa725f43948871107d3f4639488710e993f3e7358f789f9b03dc4b64fcb98e231cc7e4c73f054a25e27e3cc511f0e314a7e2c38906ed3f0e0db89709f8325b40798e3901f13e8e46788cd12e2011c4bc4f9d906620d47bd4f9f919a21aa7d6c09512e53ea659a8f85166d3e965a98b551f4318bc4b8815f12e53ebe5a189bf16893eee5b08f8d16c53ed658480ef16153efe7df8b1b16122c2c7da8fbf1f723eac58d8fbb159e2b7c5788fbf163a2be45814fb595c626dc5724fbb96162c2456289af158d3efe7df8fbb1f562b847dc8ad31f6a2b0c7d88ab31f5e3e847d28fa91f5a3e7c7ce8e151c26290a7cecf9d14a13e7e7cf8a5e9f5b3eb45344fa99f5229da7d2cfa5150d3e867d08a969f5f3ebc5524fbb9f563ee47db8fb11f662bd457b8ae315ca2b7c5678ad1158a2b1c55f8aad153e3eec7d38fa314fe2a0453d8a6f1e0229b27ddca8f15122a2c0788fba9f7f2be45834fbd9f7a29ac7c08a6c9f7b3e8c5374fbb8bc225b27d5cad51f162b5a7dccfb71f6a2b027dbcfb71f723eac7d38fa315222a4c5458a7f150229ec5378eff14d93ee67d98aa09f6f3ec45574fb59f6a3ecc7d78aa29f6b3ec45584fb395323e2454d4fb1954e3e0c5544faf9f423eac54a4fa19f4a3e845424fa59f523e9453a4fa99f5a3ea45334fad9f5a3ebc7098e1114813ebe7ce8a4e9f5b3e7c52e4fab9f423e9c5414fa19f4a3e845394fa59f523e945324fa99f523eac7088e0f147d3eae7ce8a4c9f533e7c52d4fa79f423e8c5384fa19f4a3e845314fa59f4a3e9c7078e0d14793e9e7ce8a4a9f4b3e7c52c4fa39f4229847d18fa51c16382451c4fa59f3a291a7d1cf9f14a93e867d08fa31c1a382c51d4fa39f3a29227d0ca571f3f25a45294f9d92ca29127cdc00913ea002a7ccc00913e6002a7cbc00913e2002a7cac00913de002a7c9c00913ce002a7c8c00913aa002a7c7c0051336001a7c6c0051332001a7c5c005132e001a7c4c005132a001a7c3c0011326000a7c2c0011322000a7c1c001131e000a7c0c001131a000a7bfc96b12ce261a7bec96912ca26127bdc96712d6260a7bcc96512d226027bbc00b12c600227bac00b12c200227b9c00b12be00227b8c00b12ba00227b7c00b12b600227b6c95700153dae4aa800a9ed325440054f679276002a7b2c93900153d8e49b800a9ec3238c0054f5f91c2002a7aec8df00153d6e46e800a9eb320440054f57901e002a7aac74b000d3d4e3a480069ea31d1c0034f4f8e8a001a7a6c743000d3d2e3a080069e931c6c0014f478e2e002a7a2c71500153d0e389800a9e831c440054f3f8c7a001a79ec63b000d3cee31c80069e7318dc0034f378c6a001a79ac633000d3cce31880069e6318340014f2f8c16000a796c60900053cae2e880069e53173c0034f278b9a001a792c5cb000d3c8e2e480069e43171c0034f1f8b8a001a78ec5ab00053c6e2d480029e33169c0014f178b46001a78ac5a1000d3c4e2cf80069e2316740034f0f8b36001a786c599000d3c2e2cb80069e1316540034f078aca000a782c56300053c0e2b080029e03157c0014eff8aba000a77ec0070ab6001277dc0070ab2001277cc0070aae001277bc0070aaa001277ac0070aa60012779c0070aa20012778c0030a9e0002777c0030a9a0002776c0030a960002775c0030a920002774c0030a8e0002773c0030a8a0002772c0090a86002a771c0090a82002a770c0090a7e002a76fc0090a7a002a76ec0090a76002a76dc0090a72002a76cc53500113b5e29980089dab14c40044ed38a5e0022768c52b00113b3e29480089d9b149c0044ecb8a220022764c50f00113b1e28680089d8b142c0044ec38a120022760c50700113afe24e80089d7b126c0044ebb8932002275cc49700113ade24a80089d6b124c0044eb389220022758c3b700113abe1da80089d5b0ecc0044eab87620022754c3af00113a9e1d680089d4b0af40024ea385760012750c2b900093a7e15b80049d3b0ad40024e9b8566001274cc2b100093a5e15780049d2b0ab40024e9385560012748c27500013a3e13980009d1b09c40004e8b84de0002744c26d00013a1e13480089d0b099c0044e8384ca0022740c177000939fe0ba80049cfb05cc0024e7b82e2001273cc16f000939de0b680049ceb05ac0024e7382d20012738c167000939be0b280049cdb04ac0004e6b82520002734c1270001399e09280009ccb048c0004e63815a0012730c0ab0009397e05480049cbb029c0024e5b814a001272cc0a30009395e05080049cab027c0024e53813a0012728c09b0009393e03480009c9b019c0004e4b80ca0002724c0610009391e02f80049c8b01740024e4380b60012720c059000938fe02b80049c7b01540024e3b80a6001271cc051000938de02780049c6b00a40004e33804e0002718c025000138be0028023000d38b60028021000d38ae002801f000d38a6002801d000d389e002801b000d38960028019000d388e00080170005388600080150005387e00080130005387600080110005386e000800f00053866000800d0005) (ReplayFast.packedGroup 6 0x25e48dc91b712da2a2c2c38a88a37325c4545804d151146de5449117151546d66218f91188946ce63f8f8f190146c66468977236232341638c8ea36325e43aa8c8ea35f46bc4b68d47075235128d7cd45218e351a8d6cdab223e36b284dd09b1bae45646ea509b92fa426c6eb916b1ba9426e84d897e9ffb37dc7cc8df8a35737fc7cd8e00a00b400c5799005233e3ee45675003a00646ac8d48ffca357467c56651a9956a01fc55b51a796de25d43318b70a34b08744b951a382aa070c0df51a197ee09045fc519f958a3eb4563519d9982335466b8cc7199232ec4f28cb0a33701d40354e7192e206dc73881baa3333e2c7be519785360b0413b51958ffa1fec4c55193913a28a444b51919b1610ac6c6518f915a226a8c6c751231722ac44d51898f3e25da8c3c97912e2234c82a91870e7246128c3d1470f11461682a8f7aa30725c43458f331e2e3dfa794c97d107e28744204f2392da3c8c79485eea2ff45fc36b907ca3031efc4bd4f3392e2446c799868aa2ff1b6436e9044a2fb25cc112821d01163df411a8233131145ee4b9913122f3022c7be51779a2e346487187f712f545d60f18198a2e725fc47e8a2b120945c61138972a2df398c72e8202a2db225c508889ea2d713548b4d15912f9459e25e897ea2cb25fc499882711f9458e19a8e970675458640f88211ef5457e338896ea2bb1d444bb515b8c9a25d28acc91909b225fa8abc1e703d23de28aac915102e241a8a9c9a9040d45464b7817f229f25bc09e81c303414536115813d0411452e26e822f040945260f4806aa28f1d743af8f7aa28b02d44b65117a22e01244b85143883e10847be514187b60f647bc513f88b2117c4c4513d8f461ea47bf513b92da17c479085eca2731f044bd513789a20f0c2615135907625f2899c22b044944c610e82231ce644be1168f7ca25b01f4070512b849e1ba2894cd8b10ea3632893c7f30ff23dfa892c97b1efe16c481c87c6a24722ac3ab8896a243080c4d28206a23f22d44bb511d827e41e288dc68712e144664be8421027e102288bc04b0b1625e284bc4f9212d445635686a91315444e35586b1131543364b88979219a11dc85082ef036e3a547388f7ca22337742818ddea13737546eb909b123a25ea887c68f13f21a32886c7571066225a885c7210e4625f42718312a213270c0de5089919a4222883c87710f2262a882d08311f9440e41588291ef544061798978a1ff2eac5e050fd97ee08c45fc50fb93f617da87cc0fb12d943de3e4897aa1eb3c647978f7aa1e71cf446b9076a1e31ce483b50ef88622622876c9712102271482750eb88fe0bd2874c6190c1d439e6df8f951b8143967bf8735072a41da871cd1706963462870cd8b1b1a21ec43e8f7ea1bf03f44b650dd92da26ac07b50db9202285c48350d999d233fa84fc64311a61d4484f50d79aa23e4c6a950d591a62282865cde12195434e396897ca1a3205425d84d312f9433e1e184b8a19b25e423b82f2a127424c6f550cba12637a2852d0a512f54326437886d1315431e40683a512f1431631f862d20b1430e498892d1315430626884c0a17f13044e884b6a1770a0485d50bd928a24c43868958a1771cc44be4f3792de19c479b866ea173218c51a8866a16f192c4a4889ca16b0e544bc50b389a212ea858d09512f142be26b90ad83d612f2855c3c312f942a635b860ea14f135c25e50a5862e275c18c50a391a62262850c97108ee413a84fc89b146e226284ecd8b0846363284dcdd509ca375a84cc79313fa1e4284bc1eb098542564bb8777144a1dd2849cde51f2e379a844c8b30ea24222848c8b30ea2192c44c508f8d8a1b0c7bd50838f6e420a846c6eb142e1bc2845c64b113942264a58827113d3c6e78d8f7aa10f148444c864b12e9421632188a0a1071ed47bd5081838225c283fc68714121a2283ec7990f36262a83dcf7f0e4e1dd283cc40713ae1022838c97f03d641c283bc9790f1628943c450758e5a245441d507392ea252432586eea0e3134c25f506f9166190c469906d8ea22262835c97920d2276c179506985ee25e2833cf970a2541961ce8978a0c7051c312897ca0c30f0c1e48fe912fd417e25d897ea0bb02042db897aa0b725c40ae84711f8541667c286bf0c2e183a82bc6a30d5240e282ac9710c5a1a1a826d04d0e31414e1a483451ef9414631f9036a09f06ec4b8504d8dae1b54822504b8dfe1c044c550498f1a28843c85047905e20c47bd50458f3a1e5c7bf504392f21d844668788a08324cc4bf503f92ee15b43ce877aa07b0ef4261503b89ee12da81cc7e10fca3dfa81bc62d1062183a81ac9710d22281c34550338202040c7be503192e613e4048821ca05f13e425b502d8f561ebc7bd502b8f1e25e2814c07301c1409e7038e169f8f3f1c62e50259f8e316a811cfc718b140867e38c56a03f3f1c62a4fbb9f762db280ecfbb16d5406e7dd8b68a0333eec5b350179f762d927d2cfa516bd40567d28b5ca0273e945ad50119f4a2d62807cfa516ad3ea67d48b40a01b3ea459f500b9f522cf2804cfa91675401e7d48b38a00b3eac56f50039f562b72800cfab15b53ffe7d58ad89ffb3edc55e4fb19f622ab27fdcfb115553ece7d98a9e9f4f3ecc54e4fbd951e3ef47d38a809ff33ef453e4ff792d6163a7fac96b0b193fce4b385709fe3)) (q (ReplayFast.packedGroup 6 0x31f28d4d1b3191540268d88c98a02340448048fcb18f540268d98c88a02346c464b5013a02640447e58c78a02346cc6435013a362325280dd01b20263f2c63b5013a366321280dd1b119253f1e7e3901b23d2310280dd1b5189d4096812901b23d230fa80dd1b51899408e811901b23d230f280dd1b518954086810901b23d230ea80dd1b51891406680c901b20162d2c8095019a34e2dda8cfd19f203240448048b48a33f469c5ba4fff9ffe467c8d48ffb1f4e3fe48dc50c7a18e0ea44b6504d9f221bcc82650658eb61d448328370a26344c44b953019f0a061c0ab812ca3c7345c68c917723c547de1c291f6a5ff0e144bd891523ed4bf67c185b10b594bee7c1807100d54be6459906ca5ef464c44e848112f1465e7c39196a5eb3e141e0813702594bce7c180b1011a01aa8a9c22b027a454c8a650b3a16625fa874cf8521d14bc67c1809100d545267c19148a23b25f4210911ca2ab45544bf513392e6054c89952ef9f261fbc40950bd9f0601cc03550f3a1e625e2830c3bb20c13e6e7cd90bca10f147c8434f9f853e0a6c1508f9f12f13f5e7eb896e9fa33e3c7e850379f0a40da828cf8520a14bb619d89dd06794bae4be8e9b1d46101a974cf8d084205540e1813f02f14b9e4b7819d1376067a972c4bb12fd437686e90f8a0f341e44be50c59062431284cd09912f142368468974a5c73e2c05752e18d1625c296fc69112e14b7625b897ea5b713044bf52d99f221c6296bc68d12e14b563478970a5a719dc4b752d1862625ea967cf870e394b3641e897c9f2f3e5c49e52cb8f1225e27cccf990a594b263768974a58f1ba44ba52c59f16174a961c7c712f54b063e1897aa57f3e844b481609fd73eb47f552bd9f0e09da95dcfad12d6170295cc7c512f54ade7c485a4a56b3e4c40952b38efe25da958c77d12ed41268248978a55f1e4c4bc52ad8f1a25e2955c40312f94aa67c2812ca54f0c544bd52a5862e25ea951c31b12f54a867c983b8a53f0c644bd529d9f0601aa94dcf8100554a660de8970a52f102c4be5295880225f2949c40712f94a46202897ca51f10244be528d9f1a05e27cacf95093d4a2e0dc8970a513068c4b75287833a25ba942cf8900c54a0e0cc896ea503067c4b7527f834225ba93ecf850c1d49ee1108972a4f3088c4b95277843e25ca93acf9104d549ce1128972a4e30bc44bc526f907e25f2936c84112f949ae339896ea4d319d44b752678eea25da932c66f12dd498e421897ca4c31ddc4bb525f9f32254a92ec77b12ed496e17c8978a4b30bbc4bc5257920225fa92ac90512fd494e7cd8958a4a323f44bf524f8dde25d2926c83912f9492e483897ea493240c4bf524791fe25fa922c0f512d9490e079896ca48312e44bf523f8be625b291ecf830b5948ee2fb896ca47317b44b652378bea25b291ac5ef12d948ce3788974a46317c44b6522f8dd625d2916c6e712e948ae7cd8536a37725f445f915922693ec601989770ade25ba805d00b1f622ca45958b21163e2be40848b09161e2bf48dd920795c602f45724fb19f622c249038af915fa46ec57180b715c948a64ba86e9141e1bb2913c19b12dd489616082c91ef1488e06080bf1ef148861c48374a43f25c40c381571f8548764b881530386420290dc94d06e148665d28695174d41d683a897ca42f0f1c7bc521581f225b2909cf810ea6160c2b352118fde1fd44c5520f92f20bbc17982951c8e3df2906c8cf241722745138894a37346e45464fb19f622c4a84dd09b1bb5482684d8dd8a40f3ec458a51a9a3522ae28cfd19f15914816461889ca40725cc0498259234948064bd872d0ffe1f028ffc8951132440c3b98566a3fb1a244b851fb8ef225da8fcc205138208228fbc97b071225dc39687c8a3eb36d44688db6a3e705047408206a3373e0c8cd51f19f1616d43fc85d2a3df345c3f38d18a3db1a840f191eb9efe3e3c7be51e9986e46fc61a51e7980e2f8c5f551e5998e1e7c66451e38fe2262a8f0c09112e5477e1b889b506f5477638386e6a3b711e446c8978a3b3445c2c4896ca3af22b48c951d5837e25c28e9c913121e262a8e8c8d3239f451c44a51cd8fc61f7c4c5503ba07625fa8e5c973045208928e4c37f071e0dea8e3c47702fe115a8e2c7590ad61dda8e1c6470c9e3dea8e0c94f0ae546fe4ba91bf04c21c2c4b851bf8e1e25b285fd0bf12fd46f683191209f7b25bc831824903353ed6017819a9f570d7c3f3897a9f730bd44bc4fb78cbe19847bd4fbf9f02159a801c65b0ca63dea831c14520c625ba802c3331a053ea64bb875111561dfa736ce6d1d223de27d2c96d1f9a26b407e4fbb868e0d0c4c44faf998e0c2c66451b7a36e3ebc7dd8fa5201a2d447d4900520063efc7db8fb91f562cc458f8b3315c62be47da8ae3163e030c55a4fb5957a2b447da8ae515c62c8458f8ac5158e03b42ec896c9f6b2b7c5668add15e62c0c7da8b16a007400c5768af91601401657c900516062c647df8b329f5f469c5bd51b7971e2e348db8b7d1f5e2dfa8dbd00d169a405480e8fb3a34e2de2806d00d1f663ec458c91b7200a2c127d9cb2f1f622c4c5848b0b165a2c844dc8b1e9f6346dc57c8b00a377400457451b7a002400c5775001a00246dc8dd8fb11f6646e47de51bba3522aea8dbd19f159546e68dc91b712da2a242c48a8aa373) (q (ReplayFast.packedGroup 6 0x22ac3968f11a4c23c44959541d92fa22ac40a93bca83716fc91e541992fa1cb431191baa82f25ec7bf90390b6a4b0a8b4c4e722d1505690194131f422182a09c97309fe057490153bd92fa4ec49de541192f624ac900540fa5ba503627c8972a8171dbc3b49262a81302e405d8f78a80f49ec4e19278a80b02e405d9388a8073dec9f28fbea80307d40f99374a7ff23149fec8a5113d4fee4b79287137a4a229fcc97b04fe0d1495153f78d8a4f749ec908ea7eb25fc27c90bea7e7048408f8988a7e3196491653ef92fe13e485753ed922a25fc8b581eb22cd4fae9168a0b25914fa60f881ef26e94f9e4b9822b02a645c29f2c6550ca23dea9f1c1831ef1442e885897aa4733eb40499238a7c325f44c590c9117249ba9efc7050e1a432278ad13b24623c549d853dd8c9219147bd53db92f6138c0a192d1040209f48ab53d98ad63efa9ebc3c1077e3de29eac02f22594f4e7bc915727994f4609a93cf82b24aa29ccc0b92731452605c9148a79b04d40bd92a8a797195c4698894a79325cc11693c7811649ea9e2cf8d20a54f0e7d0927aa783191487453bf9efe411439a92aea77b25f4931926d0e5218847bf53bb9032206c7bd53b98e424b3a9dbc4f90a0649429dac1cd03a6414a9d9cf7922ae4c029d8c87110e63dfa97ec5b925f94ebe8df92c8a2e325cc93989b122e144264b89109209d4eb632588ad1141485e1e29216a25b092489653ab84aa096c4c4539192f64e449c1807921494ea638286f521194e9e01780bb02fa4a6a9d2c29f25794e8e09f927ea74325fc26b81f122cd42be857897ea73f25fc27c92dd273b07d40f98f78a73725fc26981ef24814e66124807101c14e5e13e92bca72b46fc91653938e0a1bcc96453918386071c829538f830248b29c6c25325914e2e0ab92a8a7130f5c1ea8f78a70f4a0c4e39226a70b4a249c1c1c3038e3df29c0c07d25a14dfe32588b32325452604880712291475e32591d6a6fb25bc1248135244d4dee4bf8915103a491a9bcc5d524794dde1c587ff12f54dd616582cd1ef14dce41188251ef54dc64118737259d4dbe3978976a6db348c69290e31a1633b467b536b92ea190437b924ea36b03a44d380e2a047406c9968c0320423f1c60b902323664cc45f791b5194e4c3499b8c052026334c98290d91836339467c9025202232a465f8cd519ce33ec99f8d11268a348c9a38d3126963fec9a98d65212635cc80a8d83204e3654865931b263d3fe66c78ff8a6d335b46c053679ada35f28d4cd611a7a46a29b2cd1b1a594d8e6798d0ca6c333cc6835305999a3382986cca1196d404e6508cbca36b46d480951b3a36a46ca810cbfd1825407e5fe8c18a6074c0c5f3501b97a22f9a985cbd117d9401e8038bc0a34f469c5ce531597062e7298bd1a7172d4c665c18b96a6274c4c98c8d1ca6274c4c98b8d08a6274c4c98a8cf4a6274c449898ce2a6234c3c9888ccea61f46c49878cb8a36346c4985901b203e319a8d8d1b119454c2e9859021261a30aa985d30926163052984d30726122ffa983d303260e2fa2981d303260a2f4a981d00726062f0a803d00f200e2eb2807d1a7201e2e628d3d017234e2e128f6c69b03b647b29afc9750caa1c1c2eb86e6a153194440d8f850c5a186c854535d91b6164a9adc94f0d694d661318192a6af098c0a653558756026284dc48d05153ff62828162a35b14140a5519f8a4a0a22806d00d161e467c8d68b26a02f403480b8ffd1621439e873909aa63b4c7484d5321a1ce4c829a9d31d26414d466c48d9aa69f361c6cd534d9b1236629a5cd871b314d266b38d78a68f359c6bb53459a6a3e9a9a1cd151a514d066898d28a67f3454693533d9a26349a99dcce91a014ce66758cfea66f330c66c5335998a3362999ccc519b54cc68048cac9f8f307c7e3532f98423f1a996cbf318114cae5fa8c0aa6532f245ee532797962f7a8dbd1b7177140068db8bb6a01b40348008aeaa01b2b9c57f50279bde409a805cded204d40566f78df2a03b37b46f95325a64a2e827d9d325173d46de99291b71745406680c8b86a64b4c947d9901d202a402c8068b4ea64b40645c55323a0322e22813cdf1204d424e6f19092a137374c84d53219ba2426a904cdcf24114c7e6e69208a1cf36a4873531d9b4e439a8dccda523714c6e6d191b89ff336847fc51af9b3e3fe27d3cd431f4d3fee6a08ffaa1af34fc86b91af1a95435e86b8d56a633341498bccf1262b337c989cccb262332d4987d1b1193d40266379008a02331b4808501398d6404a7e5cc69202546ce632901aa363407c8d891b318c63f2c63a51b3a366320a8d8d1b119213f1e6198fc6a04b30c48125023985e408a8f4cc2d204546d66149020a03f4c3480f91b5184e47a461c51b5a36a311a986cc1126172fec984cbe5260f2f3c982cbbf26072ea4803cb95201f469c5c05017964a467a8d3d1ad234e405c8078b471646401a8d3d1a716e546b65868ffd95ce2bea7ffca7b1ffd46ae53c8ffea04f409c8d58ffd1bf946ae8d58e04a04f409c8d68ffd1bf546b68d58e02a1cf439c6de91ad1b65439e8738dc6a37346e46dd91ad1b6146e68738dc49ff33fe46dc91ad1b5d3fe68738dc29f4f3e9c8d78d4e9f4f435c6ad4ffb9ff646bc6a64ffba1ae35628d4d1a9235e35228d4d0d71aa9402680491a91f96) (ReplayFast.packedGroup 6 0x55a64bb872d11564acca0f8f519ea23dfaab3c96d0202022490a5565974a2e9c0ed81e31ef939de9138e77250d558e1008e790409558608281071311557e7528f7ca74325bc31188ad24c942f604890bca19f25fc26890cea3b301348ec8978aabb25fcaae93a1228155764bf84d725b5405e806901729a62c22aadc4d3295d55662eb86490afe4f62aabd1bf24e5555626b92d0a3533e347bf53458a42493aa18d50313c6548280cd465172625c44b78b7f292640645cd8baea3eb47d4a18531da3ea4c72a30d461268953a6a74946123513fe68fa8ff8a35f47d48d750d7a8c2435a991d465264546cea2f91b2a3635194a2f91ab236232f27e5d45f1f954c26a3291ab26123062808d45f20214cc6a2f93309f6751947d95553a8ca40628d3d1ab28ca469a992d46526494c3ea32945f23564c3a981d46523564c0a983d46523564c1a988d1ab28ca517c9888ce0a62f46aca329316aaa346aca3293091825401ea3291ab200d403ea3291ab201d405ea3291ab202d4036a3291ab2019408ea74945f23ea51848115329a0024ca2993d001264d4d4e8fa9352a1cf47d48735321a3ea4c828dcd1f523714c6e8fa931aa69353a49a45347a9d24d1a7fdd4611ff53e9ea308d371f4d553ea748d62a17753a46b2536fa6de42ec4bd554d89f611b41cf825d0a3a48aaaa5c103006203a2aa4c15b2551551e7bc829f066955164ba935f0e0e195c7bd85d52459550e9138e4124fd47768ee8974aa830574939553fa1fa3012a9ec8a31152262aa9dc6df0db63dfaa9cc39506e154de7bf93b10e6a219aa9ac0e7133a0392a99c73928d14ae69608a19257154c63d887b31ef554be4b680b5242954b674e8f7caa5725ec82990a4aa53223444892c6aa4f25e42c288d7259554965fb823f17f1548e1a78357131154861c28376a15b25fc27c90acaa3f25249e5551d92f60e1485254a192f633bc87194a0aa3725cc27f815d24ed546640b93b124d9545e8948d94aa2b1cac7bf5513a356519480790ff200e48645c9551180fa01fc89c550f81c62694073550d80ee08b4104550b82ba4752a54c4e3295154264ba922f249e175c84755079966335ca82ccbb19363292a81c38506f15406a7494611ad625f46598ca71976335c6738cfb1a1e348c6988ffb1aca35cca7e8d6f1ac6435c6978d1f1a1633dc67294ff99a6326c98654fda3ea3614a55935126424c6ca7dd093263e432ca7354f98a4248b2a7bd4f329eb3edc44a54f38e9e1d4c7bd5439916650e2a78c37b28560afca0454ef8a4225fc4a48974a36f1d4444d54e5872a0cd2a76c8ab113d4006a32900129da2e44a7594e5236d53b67d991b6a9d7524c5be54e99aba20b46af54659686418c5a2545fa8be25eca328976a8c351844bb54e79bea409aa72d0192649538e90c8b7ea9c325bc017845d29bf050c91354dd91ee23bc43054db92f616d43fc9180a9b300e4016929aa9af221c4428f7ea747070c9d153f9a92a4fe47be54d592f240ac7999044a9a72c840848b1ea9a31c8489a54cf85460e5419f54cd81b2034c96854cb80865326017929aa98f00b401b929aa8b30e544bc90c7208a51649df54c588e2115aa41c8ab290542164599084a987224c4489250a98309f4a5f54499ef6400c3139448a97f0a7495e507fa0fe25c2a5ed115256d51160429444a977131426154b98bf617e44c554b7858652d61ca91dea96739fc7be5457a8ae4acaa58c3011ef952be27b84c29faf25bc349861d1fae27dc96954ad81065112a55cd951b2e42746bd8d7ea95301f4a3e4f1f9e4a3c7c91a54a79afe3642a52cba503ae2e9aa51d21917264c62a50ccf7293f342c68f500d95f24032a4ec11924e93ffe2fc907ca35746ac7d88ffea937329465d5499974a1a9c5d3549781ca38fc070549592f601e41a490a4a9272e940e58ba6a923345c1ad8d18a91f25bc7be938300624feaa46d427287950cea198978a84f25e43ce9426a8933e74a24548b92e218ac4348f3d25a952266b78d7ea90f25b40499242a90b25ec9b78965050d520e4be88b3223e51c44b75481a03a402aa3fc02f27f551f60a18200a8f7134c2615479873243e48b19032a8ef20cca3451279a2e449c68c54758ed644e2a39c1191ef951c60a1928ea8df22cc44b4f27a1ee3c9c89c546d92fa2074a35c72d1156508aa34c71f259d519e16282bf1ef14ab64bc92ad143e40aa84fc8b3213d519662f90bb18c1518e13e8f78a8c334e49bb8d3aa8bf317c9b78c60a85f1074a17545d8e5a2112a2dc61124f951664bc90c7073241242bc896ca8af27dc9584fa992ee1cb47d454558b663dea82ed05d01c1514e81980fea8a32c8458f944f822e04747be544da4fa3deaa25c1d51f2951267bd861324f9511e6878d22a88b01b494e54439a4634c2a20c045274d50fe75a8988a87b25e48228f7f0e664abaa1dc38506e53c3e9328f0f24d150e68e18896a07f22fc81f5427a84e25e2a1bcd731b063652a1ac39d23bd50ce39e88cd255d3eae7d58f7ca8634d4c98d9093263e4074865900aa85f106c4c4542d9166190c4678898a8570ddc4ef8372a8532f545f55427a84e287c4bc857b11a640aa8fdd1fb14324972a13c9790af6234c956523d8b6648f2879c58521e550962b58f7aa84744d479c9262a84315a47df523ba47627fc918541f92ee)))) (q (q (ReplayFast.packedGroup 6 0x11bc20c5693904a43a2b48c22f0452262286fc08721bd5a3e3798703249d5a3645288c711415a2e35f86c11ef5529e6b794a6ad13331c89e8cc8ad0f25e423f9685808e4962b41d623086e2272b40c47f12f159fe0498399066959f639387ed25854c96612824f18454d269a493252cf62e6a992d325176559ee5d28ba7172627345c855859b1656146c65623ac4659e64668978a89b4dcca2656778a3e50eab3ac97d0c461cb4b39d24d145e44d2b38d169122a4a92b37c979052a0cfc7509068acdb17f43018f7e9d0b08047428202acd745a42509254acd3079c1e99548accf01f412496658402598e4e781feacc325bc7d882492511597e40e897c9d2f3a4c74b929eacbb3a9474f929ea0533de4a049028acb70a4c95e53a192de1bdc9d054cb830a532ab2cc97d259a286c93656578baa175c7bd565592f2011c1ce9258aca707240e28988aca320748478908ac9f57041b94e519efa44bc03d8e599cb2397c72892e2ac9b227c5068894ac9725b41cc8fc0ac932dfc98a896f175e2ec4a498b912631591e4b8900322355916aa791179a3e34848f78d0326c141fe4b888cf20fd47668ec911712d9590e7d18fc2ac8316042bf9258ac7f16042bf9100abb354c4aec551592fa24549d895192b32187ca8a563d9b2246e2b1dc20713520822b1cc1cf03aa414ab1bcbf7047a2fe2b1ac97b253e26a4951563392fe134c920532ba6562f8c5f7563192fa245c89a562fa11a48bcb16c52112fd58ae8b489152b693f2e14d8395066942ee2ea85d71f393c5605e92c6a40f2c24903900ca78b331c66487a712ed45669de897d27624564502892b24de3f4c3988f7f278a4a8a9efc96d27be3c527d3cfa721754d1e7d39346a3d347a47e54fb39f662eca9a4d325176942ee85d9348a01342ec6ba5011a022517c8048caeac5340446555627a02232a27fdcd331ff55896871897b224e1a7c34e91e2ac47233c2428970a77f4efc4bc50cda1424332af8cef52be1576677795d8ab873bb4ae15085919e209c8425519aa3225f2a60c2bf29814e064bd84e327014e8e9d1896ea99702cca6555338e9e54caa3bc75728ed442e38f910aa81f1aec4bf86bd281d4e4e9c98974a6e31ed49b856218d7216cc9bc53d182f64f429d4d3a912e9587e4bf8915102e23fa860c82712fe205441690c112f947168e28976ac3b45a427455fd858257f2af1c0412bc5561621a9584ac370f1413e9196a79f0f4c9e752b9a57225ea8fdd1fb12ed4fae9f58974ac331adc30b864524f9585e35c85b90b5e4de28b5c52122d6239c8b35615a6de25941415315a6464c52b09c96d010e4852b08c9332495583e39688ab24c1583648d9248ac170f441e98f78ac131aec9235607a57a3de2b02c97f22824902b01d1412579580648a897eabff1cb44bb55fd87a252faafdcd311ff557e68a38978abef161488d55f5905a209c92055f1abe225f2af9c7ad12fd57c69d88621259957be30d927cabdb209c4bf55eb9252497aaf4c3cb079a3de2af3c39d06f957964b69215133e43e2a30d461268d578e059817d29915786aeb91891311577e807900721fe524c5c851d9a3b2161c4b851ada35a064286fc96d242a268486f4e519ca239541024fefa6de3fbaaeec815119a4eb286bcd1f2a9f553c69790d6a80f501c4b94e5f9cba398c1024e599cb2397c10255db9c5a38aca28551792fa35a46b78d8526a24d4c84994e721964c7ca8b931aa887510c7fd5189998e462466455d9a2c21c9496755d79992331c18295d592f247944bb55d3998e27946645189a3120c244bc5365a6ca53a2ae8ccc90eca25daae7d1291afe35ac6b755cd808e25c2ae5c65f10562252ae4c751223e227a821c9790e7a410aae3c653119e20ac44e4fe7919a3f9aae2c8cf20062252ae1d02d2479570616389790eaa25daadfcea11ef9396e1008e5b040d56f65f58c00ab77138c03e820aa02f2be480b5437a17650da8ced19d2a0d468e8d18970ab7300c40e381a4a25f08ac89755b789ae130a8fec9710c56235c8fe8a0f25ad4f561c280bb27a956d64bf84f703d64b9289bc4f9226d56ce4bc8fb913b24402ad8c93322a94e961e893a4a1df362c6c6919121dd54ee5fb953b17f156be7218e4701bd56162198f7d10f65612ad6cd951a62360c7fd95aba17635caad4c6f9117a497aad3c97b04fe4a9a922d243136649129e7c187279d5696831924cab473e849544e879d0e2622ad0c33b13b20ce29b7d36f12ed567e09b813925994a9e4bd92a3134e4a9aac9ceeb1dce564c4ba558fab1e25f2acec093067555e64b89579214325e44b8803f08ee440472490a0ab3700f486e559992fa245440b958eab2f08a4ab95595812625b2ac9c6f727ba4b1aac8c6bb12362422ac7d2cd1406498aac6c7f92762562e7c483551ef95626098822b2241561e0498972ab0b3e247bf55838e764b3aac0c917121155fe4b99273135649eaabec1352af709241005579808e4332abbc8b3114155d612782009c83390471b9298aae73ab475d89889fd3235c7f454d192fa3dec9b994d0aae309647e1556f902e24cc484556b902e55aa914d229259246fc840556da0c64a0278dc6f70df64a1a7a4c0932489394e7e68e532485559eab38fc122c63df2783cf071e923c6aab5c933210624227a8c38528553c469598f111ea1) (ReplayFast.packedGroup 6 0x5a763d6969caf7b43fca719744a9ff32cc6538cbb29fd494e4049252af77360c6b7963d9b2a35fcb1e94faab17345c68c94912b16449abaac1512ea95ee63969138aa3325f477a8ef90c425462bdbc97d0e565caabdac7250e724b3abd9c6c30d8a451c84787392bb15ec634d86a11efd5ebe09a9668ae9f2fdcba78bf8af5b04d495457ab9f163dfabd4c143267148fe91f8f7eaf4f522c7bf57a58f5a1ceca3b54bb89de52ea989cd1706a23462a32d06324fd46ae4bc902b13f64abaa2fd0e319d95a7e6bd8d7f2d3d53a698f90caabbf13142658988a67345a448a92aaa02f093c96356ffadfe405a888ccdd22224ce2a73d11129cd52068888cdd29015d16ba296ff2bbd4c9666e96ff2e8a4c94a74945f235651949898d2caa2f4444a8b54fda22253f2a80d11119ba5402a89d7452dfe544a8fad11123e94c1666e9304a3635d14b7f932523614c26b7f974526114cee66e933aa1b3337486c51a7adfe469a987d6ff2e8a4c3a981d6ff2e8a4c0a983d6ff2e8a4c1a98bd6ff262d5546b7f97452aa1401eb7f9745200d403eb7f900ea01b5bfc8065023a222337481150ffae8a43fa994d74526514006ba2900117922f7a849d1112125432e88890caaf47337467257a1ae8a2f1abcfd74517895e7666e8ce69d0725ccb4889891d06077c9398fa125a95e6e4a49623103a22ac45086571f6e25c423b9799aa6625e2bcbd16909a6491abcac243038a49fa86ac6571156252440e875121a95e4e4138933249645548b492aaaf233edc450523f92f21cd49df89fb205543ee87d923ea87b25e4403857928795e3e4bc88070afe4b2abc6c1c524e95e2e4bf84c509da4b6abc4c73d10d55e1e4bf92db13a64902bc2c13725515e0e0a184d32555584e12b810b2c255e060a892a8aeff0e641b8543fa52650fc761d2ab1d864a4a988d74519ba5bfc98793052ba64c42a7dd111264253eabbed0fd17c15dee0f58972aef345a4bb892d0aeef22b43258896aeeb447c9435773915625dabb8c91500fa25eabb7c61b2c615db611d8988aed7209c90654218aea508280fd01f23d15da67d0911aaecf447c44b576592fe245cb04576382765ab2bb0d38909855d7e455881d112d5d7673c9170aeb704dc9134e819d4a3a047be5759874248aababc81d29d939ee73f8e7b25115d5609792a8aea7050cb5655d39962574c6595111a22225ca993d745178e4c9a8f3cbf123cd58e64bf8949104e49529dad3b52c723eeaba8c23912e55d3e11f823d1ef95d36ae080bd06e20e548ae8978ae97148496357498cba06044b85747826e4e2aba2cbbb2e822ef2a9fc97317c62fbca9f574392fe1344920574183da25cab9fc97f09f25b8aafccee912f2160cafc573da29257a2b71c97f2dc64b72b9dd29713824a4ab9cd12f23f15cde14d8f78ae6b1c1ca84573389f25b9ab98c24f245d5cbead58d82a16725fc27c90b2ae5b195c906572b92fa21c493153e3830a4f8ab91d1532e455ca681091b2ae4f39d47409170ae4b160c8155723a25e3df403d8208ae43391406f571f92fa21c4ac7571d867a26c419f53c789f24f1ab8dcbf7046e2fe2b8ccbcd21fa2f54ade571789a6081ab8ac1432e270924a86571186f2278c1bb52cda0c64b32b87cb21163e181c302898aae1b0e7405a8374ae170e74b84c0b506f157e6afc92acae0f13e4901570582764c02b81c97908ee0b0c92c5701a02e5bfe57180bd15c95bf65eb8beb2d455bee2c288070f295be627c84bcadef589c65f50cf89a20f0c86789d325b551c64be845d28e15bd61c296f3816a0ddab78c7570eb23deab77c1432ccd5bb627c84d720be27b485756eb9ef25ba60488334adcf0f0c28f947aadcb25f44559262adc727a48b356e18d6e1ae47bd5633878658cab6fc8cf102a226ab6ec65f24f95b6e4338a2310d15b66831814322695b5e1c796d587020dd28d4c3550fe646a2b69c96f006238ec94156d19f624ac28dac10323694a8e8f48c01182d39f673e8f7c9cbb4b4472e92a2ad9f056c97a51e9a64a47a28d9d325236540969929024a65f4c949974fc7a64a3f1a987d325261d4c469929310a0474c9481156cd92f6246c89c56cb89fe022c19c51a9a3523df2b64c6570e0e4b82b63c29125795b1641388cd113d5b0e19d8339218e3f2495756c18182010494d56bf898e1334b2951b5806246d2727ce4d1c9e4692b5ec15d08315aee10c821123f15ae619f8e57066950de27a850124a9495e4bf891b0f5a495a99ccca5198246749998ce7267233ec99e8d0f28c2348c9a595fb286e47d28ceccc1233955b630b956cad6f07c404792faa9cf33dc688934328c24d2c9a9909329ce432c98f931b1b2a360cad595fb2d6b348c9b696b3a3de340ab58c52112924b6ab57c4f912e55ab62718200ad57447c41b882d25555aa64b8862b0d2e4b52b53cba50d5e2e9ab52c9710b0a1c1c79956a3a1fa3002b50c4cf1f3152069928d7b2616300460b91e9194a32ec6688ce519ee342c68f954f2012360c9a8901b204246cc986930526c24d946b88d7f1b2e4c6c87390932902432c90491af2d3f36446c991291ad64d9aac2cd8b1b1a21f4ac254b1998e33247d794b0ad3b2454ab751dba5be4b548ec91db24b14b4e96989f724d15a6e831881720e95a6637a86fd13155a5eb4891bc9ce749e473991a4ad2b)) (q (ReplayFast.packedGroup 6 0x4874946825904aa25b4c0c906930aa0a6c7d68f7927a658842519588b0db482c73a90d0a57f3df48bc95231cc2503612a92749cf7395473195a09ceb13e44b94ffd895612a4c0d93cd1ef13ace769852112de0924b1189710cae5cb44168827102a20ac4be97830286134c88f8eb32522226424496f109163e0c7fe981b1cea0e544b7802f017639eca6494d905ce5034c184e759ef207bc954905f1cea13e495f580da7066034b29586b9f624982c1bd2ab252a12a4c1b58299ad6541cbce8cfb1a06343c9a194611af653fca8097a31a2e3464a4898290ff25612c34c89b1426227ac33c8ab102a6054509889ab00b1d44c025865939e49dac31c15724056186c038d8cb0bf080c4dd8204b0bb43fc5eb51cf92fe209c90586612c3e60543ab908eafc725fc413961f0d8a1b0cbf191ce9fe3458c19a8fc91fe1616e9059859ad562262c2bd4ed113e447c9555855a80e458c89757e38cbe5f8c7db5853a1fe406ac28d05322f14f166638cc9278a1e944c551a99a2e3464a4891a8b09f46bc93dd20921955496a9294b0a30b329c65d51a98ff246a2801c97120064612b23c75d12e2451c3169646aed35da493d584da0365ca2c25d54f194a347c65d8d0b30933344bd18cf6b08f08341078334b08b3acc75b927eb087331c1808cc8b08353fcbd157b9922a5ee2c1fd0c3121160f639696e4b0774ec443357b1974a2e9cab28f8b2f6160e60488f78b06f39fcc1858299a0633f4c1458359a16435ac17c091305e458c8978e4b041545e619f833b052a45e2c19cc1723d160c619f96b92abd60be04892f122c601bc7be582d85360cd2c15d12f041560a6687934326da5184afd934b2b56360cc13cd95304b4c6ca7d5823852a41a2c0cc2d3067e605cc0c582183de07c4257981fb0363de2868c82d104e4342c0ec4df1311606e14d92bcb0333ab44c4581789da3b1c19f5815902a53b2c09c4ed0992459ab50c24b2d416046af4947ab01f447c44f580d89da5ae2c05c0bf011e490ac04d11f2f05601e21984351ef9601640a9805119a284ca765805919a4632c01c72d122a3c9ac00cd8b10ea3632bd9c949103a4eb2bcdc57b25c1517e67c8d0b222e517c68f546d81125792b64d6c912e544aeb2b8f7b0afe3efaabbc827129255dab64d6c908ee25e44bb8447089244ac8ef946d12e951ce0899472a8b320a4a9955778c9655da761c72d11563b0aa36c4f9073225b43a88443088e588c0f59097217e5ccc8b48827129251b44be94592f7e5e6cbd997ff8baa4bf2bfcd7f912f95ff630986292db95fee0f99746aff324aca0e57f781264912872d1bf24595b264ba89710cae1124223962323be52dc863839912f225b42c296a50e0e5b2487285d50bae461a872c979218e48c489d8f1312ee431c87257f585c64af2bf9c0d901ae4a1abf8c4c904095fbeb2b911aafdb3decbf5c5bf2c41446e38391dd142a48ba828c72d115624ac89a56d7a5fa3dea8cbcc9b2621555eb2b913aaf075e0c4be4e99870e3e62bc9c827129224ccac84ec38c422112925d30d26093d2e38f95829e9b3d347a590f6afd31f9495c512b888610dc4bf8827225625bc4ba89492fd25d044bf912b12ea1b0c36296ff26464d2499397a12c925e7c5ed932b104e2524a9f932f12e62f8cb049719183a4094808896f049243f45e68b7f1b9235ec22184370892112c223962312ee5bc4bcd897d1ad65ceca7097a902865c54a548eb52496550c93f8ec325565e4c9138ced0a06326c73f84df1a06589c7be91492f823a8c74c8ea50866331c6c6933521b24cf4aab8d0315f202d40628c0d16122c7c60b974523d2406c6529021233a46ccbce901319f6334468797a31a4633dc9a38d0b2696347c7fd95ab1b063654a7d91b91b2235fc6b78d2b2a9d555eaab84430cae3edc4b88f872765555e69597cd2daa34ac6818249295233b44b98c0d182e47a4652919d2f3a33ec6878d232bf656ac6c18d9529f646e46c88d7f1ade553c68f8d0b19ee5e8c6688cbb196632c4175847708e60dd419b96911d06036cb5d9556afd35fa44bf56d5871a5b52bf4d2472c3e5ea44be512b92fe209c4ba89492c1244ac4b981e70c9625244138449088e588cbf484430c96588ca04919712f255dc4bb57e992ee55dca9c8978a25725fc413894912e6192c2218437225625fc41389490c96588c36286c32fd225da895d247276e587c99c897d20c604ec895897f104e252432596d70c96110cb119409232e25e4abb8976adaf25cc21b84432e763ad44be897f104e4edc22484472c4625dc4599577114225e43ab847708e60e54b6b897106ea41441c3969123f20354aa2911aab2b49144b6560992fe246cb04512b92e6093c89581f7249e46fc500959524f1446e4b9896d0732024cabf90dd280e49e47d091d9237e446abf4c8b32de22282bf3d1472f1d5f96867897eaea32fdcba88bf8afc7451cbda57e192ea252432586bb258d5f7e9f3917aafbb04ec95455778ea255dab9dd73b12f95f6e3969180afb324bc4c557d7902a4eb2bdecb912f7a25c2bd9c6612f655f568b19130afa73edcbdf57d1849e48cabded3172f795eee9a595ab2f755f3e8dc94faaf9b51849a557cb9016201486457c992ea25248ee57c79cc23df2be2d4912f823df2be1c1571ef15f0668b83551a315efe45587511141) (q (ReplayFast.packedGroup 6 0x53f66c194fd26a235bc6b59129304d5bce1cc96f2a15f40246c14ff7a3b23fdaa1fd5e92e855ea6c299020a52b4a4c4f49294ae771ce4a93586d96fe25bc4b88b9329264afa769d62312ee25d4769894930da209c905586d9da6209cc364feb99763a1ac36c96f30da25dc4ba8ed32d023facc3e865712e211fc4bc875108fa2714330974912fa050c4a4897309fe588cc0495c92e765ea4bca943f081e107cba0908f071a5d1c9e48f8722864e0cb75802d25cd3fae20a986c9da725bcc36897712ea25cc27f962312fe07ac7698feb29de45acb9f9873215a604c857897d105a104c1ea83d7099e22ac396918d2cfe61a4b6c913512f225b43ab87592b825d3423f846908f60e54a67837b06e225c4b758eab24021c1c7198e311d0643d4be892889fd73b4cc36897712fe25cc0f584ff2c4643449054ed3b0da25dc4ba897f12e6588c509865712e211fc4bc87511da656d42698fea9da720b476958839642048458f58818ea25704a5a8978b0ff02f4916587d92fa050c23184df255561ee0868988b0f325cc87e8c00b0ef12cc2528200ad032524b11881d241653b432b87512d0145868b09868b0eb0d441ac8988b0e725fc27a90beb0e33eec19f586f9f1a3df2c0cc1db1ef93ff601892889fd760544be5809a9da602444f4ed3877a53b44be51cb92e609548e551119836409285ad0b506e1608e6c588751b195ea64be814312fe491cbcb97a9081a4a52767d3892b6957d68049516ae2f050cb8b5681ad0225c2c0ecfb722c222727d2d6b91c9256fac0bcbaf2f3d5f8e09a9548a39f135c25d51eda3da2e9ac36c96f2c460924c36897f104e473c4ba89492c125f8c4b9897d028625dca2c920b2e5a5724ba486611f6e25c493f9227211e06b40d481af276e5e5cc0b89cf03fe49dc03f80c901a23eb49bc8fa4b02f480c8d2820112da3eb403f93789d0f3344bd151cfb0da25fc4138dc912de09246bd8d0316fe554c9a497a1264e588c6ce897912ea2524b04897317c62f3487e8bd9265a2fbc602932f12ee473c905972d12fa35acba489712032050cbcf8c9b2e324cc460e90252c4e45246958e8730da25fc4138975129225cc4bc89772e5a25c48a48395090611ac4b79623239e25f40a1920b2e92582412498172b820b64a33986903ce5c7488f9715229e5e54a4783531d4a6072c0bc97930da25fc4138975129225cc4bb972d12e2268c1ca848308d625bcb1191cf12fa050c90586612e925824124981712fe25e4413894912e6268c4b78395090611ac0a1960904921d5c84793b72f2e57d44b793a712f20e540a182491d9e608c4e7915703fe606c7e580772cde0f7410c948f27064a32c11c96f028625e41249715040e08acb48948f05fa608aafad5b9229e57d2c0bd869223e56e48a7927f2f2a06b40d498172e82423cb8a917128ee523c1178fc920d20bf475189891d9a4a52c0bc979072a25f4afa89729d0f3a1cae0946730d2079c88f971529523034adc914f19da305cbe2948f23d2605c8884e8792f20e548ef58179b1610cc6c6581da52a0d34c0e55f5a76e5e5cb37912f1efa01dc0ff4eb784b23f92c1bcf8d2cd961b64ba986d12ee60144be84d3306e14844a490ad12e560de4ba986d12ee60144be84d312de050ca2c87510492588cc2d8fb71f06615c89d8972b0af25bc3a8985b2e92615cae48fb52bd144ee0f584f921a148c6437886d12da1c1c2c29231227639d67ea93b0a63f554c9a497a117b6479c5eb96ff257f4c6487f586d92ea25bcb11897912ee61b4ba492bf26aa619c4be814309a6616c4a4931eb0db25dc4bc89752c4661b4ae082d905ba619c4be84d31cea588c4b7824912ea25e44bb986d2b82619c4be8143058a134c16e82d9057e60dc27c8972b06f60dc88f9869305e434273ace7512920b1415f8eb7223e61a441695f49d6f25f4269896f02860924bc1954324fe4a541e695e91d6e39fcc0b94f103e201c4c188381070e082c76a8e869ceb5704c33897d09a60b1415f8e751da54c7e26990ad12e54d56ae094b4a57f25bcba4852124164afc86881eb12e54afe27c89729ceb20b441395f5abea4e6c73a4ed392de619c4be814309a6615caf4914912e560be0f78e7583e23de2c1bd543306e49fa759d86712fa195cc2c972cb0db25e4a5a962312ea25dcc36986712fa134c4b7814312f2148475989a3274e60841ca82491cea4344c349857223e57a48a79543305e25cac36c97912de25dc29089751d66268c9d398212c4661b44bb8757144e25e44b7852112ea3acc4d193a73042303428b83951a5611ac64d8ed3196609246bd8d0316fe554c9a497a1264e367432b888f1f6e40647c1979f17b64cac7e393311cea59bc95f9063028604f409a90751e5225f46b48f791b9644a439688731f96606c14d91352b16128cb5c833f20d224ac9c194b11efa390c5e69287266e2f5423291e708ce306c9aa90252c4e32fc66a979d26764cf4a30934b26a6424c80a902721964c7c98d8d951b0656acafd8d231a1e33ec676950300fa3eec05a820504523faa95fc979072a25d44bb8eb3134625bc9d387571f6e39d4b378f830cae608428b846b1da6092495f897908d6268c76982490352070c0e281c71ffa59bc7be80772d72548c14d833b1ef239540f793cd0946082a95fd289006225cc89792bf02a6) (ReplayFast.packedGroup 6 0x3b4c4ba89772ff6516439e87512c46572c4b992bd12da02d4872825929fe3b9c7c0866123fe47641cc97f6a9ff1d4439e94592b964af44b680b521ca3decb7095c331cb25b439e839931c943963a895cb12e2195c44c90e51dce3e042c191fea1cb22bc4b886570ea21cf4a2c92bd12da3decb7085b3247a570c7d694d523b20e6487254d592e2535495690770e061c243b7876b0f9a53fc83e50e5a1ca490a8ffd1ff255963967d6896d04b202d492191d90fb241daa7fc9230f954af6bc797eca9ef5fec16f94f729de52d2a7bc9732ff60bb417582e905be3b4c4ba89772c4652d43a894f7105a572cbc9897f300a25f4a2c873d12de4af4a7f93a731ca3a0c7bc8fb722065bfca0481f506f247a4403912b0afe1dcc3ca51e992da47a486e54ff92e2195cbf797f7237e53e450a962ea3d3035497954f78ea2572ca2c94f72e5a63944b855df820a041cab095df2065639635c97eb228a6392b7fcfb72de22262aefd5df085a4a5ac72cee731c95feebfd882d102a209c4bf897d09a625cc0f584f925c954be4b695612a5d566e4b681032b355aa64b887032d515feebfd96fea043135cb3357fbac463b4c4ba897731ba53bc4b981eb12925cfcb24582183e201c410057f59346624c7419467274e3de4bfa91dea63f01c4979588796422c7cc439450ac9325e44be935530cd5bfe5bf955326924c9cbd096231da625d44bb98dd2dfe5924bcf8bdb26562be465989791af647bc4b78d9d2e5a482c4b88b9330da5d2433098e12926268c241846b1f063bbc98f932f30425d0436286b9181a25cc5f18bcd18365fec87e9719203640949d38c17204240448f491b32c52329ca7f8cbf233a5e8c999979d19fa4cec99f947d1a5625bc124897923de145cc74851712de0924a49897923de2dfc05a8b092fa2092487e8bcd23de01f4a5493f31ad2465ca308cf928866092be8cced19ee344469195fb1f4e6094b8a98932fa25c5c95e822b051e523ac74d8e919da33dc6888d232bf63e9cc12971531265c5c741822b1ef2636ca47547db18251f2c10d6231da625d44bb982116fe554c9a493272f42588c769897512ee6374b7f96492f3e2f6c995920b0cc26384b968b931dde25bc4b89493263e4cbc7c1986d17ae25e4235848313465d2457c8cb31af647bc6ce8517181a306c81290112fe263945e68249261634acc3c8c1723d258a465f93332a0e5e7499d89732ff607acc748ced19f64cfca0d839d04b25c2c90e8c9b07023294b488cbb2e2e35a4a3098252bf6348c6888cf701265e8c07f8cd1308640cac10d20b31c25cb44b789711f065d24c6e897912e65feca5a5809ae5a25c4c339808a8fb25f49aa9866a83707ac87e8249179a3bbc8f7896d1612506c03f947cb1cb570cbf58fad12da63944b957f196fe554c9a493272f422f6c995972d17263bbc4b7897129264c7c9978c0d18364094808851717ae32cc4bc91ef1b3a02d44b68b091a56506cbf5807f179a09249859879182e47a4b148cbf2666541cbce933b2fe201fc26b87bd304263b2bf8cced19f64cfc4b990fd03d651f69f99307204246cca7f97a319ee344469195fb1f4e6094bcb947ca7e707ac5908b1f31064fccb4897f0b1db0924a54820131d7418cc61582186de02ecc1058dd92fe2524bd298dd22c95feeae097fb30ce25f2c74c38509ae01f41bc8205071e5a42c04d809312625f2c73c2bf1cd963961ce8eaab1c70e14a1558e18cbe1984c5b58c192fe07acc6058df89a64902c6ec6c51f6e482ac12c97d1ad244a4ad5934b1b066092c6dc28f2579636612792c6a6fb25bc0bd937cb1af05f40bd8f78aaa355448d958d580f64b8ac30d8611b15609689498c91b2a372cc1258cb8fa6632ac69d1a51caa49ca91ec5bb247963468df922cb19f300480f54439a22510ab09d61312d963365f196fcb1971f5443558c9a11e5a72c63d06304014c2698491e8b18b1b5c7bf58c392fa22ac3969134a5634ac45139266aa4b465c98296372a49630626998bfabd24902bf3c9790e7a5f9a728d15309ae3942c5ec4f92fbd62ee4918f96b173134ca3e58b7ade23d2c7bd58b5abd25e1ac59d5e92f0562c687f930ab15f4c0c87e9020b15b56ac6b78d831afe36546c89209a6364822c55c81512f9527ea4f8ffaa8eb1dbca3a5281a4fe267494058a9a0325e7aba5d6492f3d4d169a28a012e95629e66997a2a2c322ac32f86612de24582c52c97f1f3a622ac51c82d077a622ac50cca51fd53b367668ec51311627e79587cab13b25c45c9949326213e967d2833ea19745a495c583796422c7cc1b9450a413439c8d79093241240548659026b137418c936529792fa4a5c4de9290b1335b748319282b12f519ca5a589588c6132c1c382511f31624e1e695e928ce4e9aba3c17b2e8d5fee16297fb28cd5f4605d97d0b1232c8458f86050c0e430ac47c65f1f6e5bc4a3452c9a592284c919588da206482ac45c97f12925822c44c91b12fd42d63a895c1216946667c694b09d6f3adc4b657a9af5246ca870cd8b1b1a438421a843323315b7e45596deb10f3e3cb365885a7f64a248319134afa35024bfdd5e92ff55fdebfb896ca9033e9ca404e8382f65feab84c3992e1138c61cc959c9d5709649214e6d92fe5cfc9cf81f51cd9463604982592489609e77e8ef71df654dab51d6a312e5))))) (q (q (q (ReplayFast.packedGroup 6 0x570e49597e8aa4f25e439e88072a4d4c265f19308b1cb3f2439e967ea87b0e64ace50f780fe4802bf4c5b52fd13c467938f1121ed62ee4bc9045277e15e482451fd9a3e3feab54c8b710da498aa40d5fb2901505eb148cbea42700c49735199a3325a22979c1f525e55b6e127954aaf1f15ec8154f3b9e763dfab03d6b71ef160260c197acabcf488caf34f39a23e117493191351e723c42ab0cf9113155ebe0c197aea40f135c84b5023a02e0802acec4f92b394eee7bd93bb0c3644d2c31c97309f207ccc3155838e4a560a805c61524f95e264999788a03b40748054ea581220ceabeac25901260e64bea4ea389f25ba276acb212cda2c7a8f9c6970d32262ac3ecc9b24954b5e8ec92d6b08b27ac9204eb19d62262280cc19521d93ace8069318a64f32fca2cccd52f4153de26b807d04094b7627a92dcabbf35c46bf8d972636439c849902724f646bc6c88d93213a35a49b357f599365df2b22d3632c8961e65e68bd5261661e2bfdcd111a4559261cc80932bc9616e8ca92b4b1c32e940ef8ba6aefb404c74398a723ca32cc98655b5877a134cada5307979a4c1cb94977d2aa1439626b95b4aedb4c34c5351a197ee2fe48d0976ca3db47b45d2533b872a0dc2808cf7f20724b12aecceeb1de25762bfec82b0d6e5ff2b3ec97b0ff659f2997d32f20213f1e7e39010a6634cbc99850159f8e4cc2849d09320294076849901caf3b5e7499d58ddaf3a33f2bd0d79d19f53ece7d997a0a6934d24bd05025983a4092bcfcbb12f3d476e2818972aca32524b284fdf9fbe476aa1fd43f12fd591e4669646afdf5fbc4ba56c3ab425b0aa24d68b28915f8e0f397e2af735ee44bd580bb01625b2c09d81312fd473e8e7897ea237446c4ba5577919a55dabdac8192f69600ec01897aae0f5c1c4b95795af2a25ba9e3d3c712e557e677395f8a19f433c4bf56edadda25fab7cd6f912fd5cce0f59732a1a725dc88f845d21a64252af8cef92be1626e1a484ff072a022c1518340a98b0eec0bf845d29893a0e1e68e82b12b145cc4a56b781625adab41d11f2d0553061df94c0aab31d4caac54778f6251da7f6d0631fd93fd68ec8ff4b19b63344b9545fa8be5282740ce631d015bf6b7e8972ad9f5b3cc4d95489da73b4c4b7962312ea25dcc6e90e50cc21d64c33897d12e663840f5814309a6616c4a4973eb0af00c408181c700764a12c70ced32c4643944bb875912ea25bcc3386611dd63b9c77498dd29de5bfc905911f105a5e0a872d6231da625d44bb98dd12e64394c02897d31c22524a7781eb2e7d46ce65398afb15e46cac70c97512ee4394c02897d12e6588c76998dd12de63847c1824903d6050c2699857105a209c27c92e4a1cb25ccb11897512ee43944a494ef12f25924c73d4b5058a639a872d6231da625d44bb98e12c4625dc4b789751da6637487280bd12e625e47c185d52ff65fd489d920aafeb25f44b6839d0cae5d244b8825908d6268c24197f5243a3f34c4985172bbd5fee4bc896d017a2054b96897104b2268c7f25411870a5042c70d10331c2482ac5bd103316d43964b9897521ca25244bb94ef2ff660144be96231da663740f5973ea1cb439465894f712ea25dcbfd980512fa588c76998dd09a62dfcaa993492f422f345ec896f028609246b594590ea247946bd91ef264e3674c2d8eb31a565d247db8971203261147c1979f1936615c5ea882d104e4a5cc3e8dcb12e643f40f596ef2e2a5c5c97291f319da303476482291daa523c4c48be31c523a8c752838117d66184811986d240e55841c892a0a1cb5fec16f90e529de52d2872c97512ee5fecc02897d2c463b4cc6e84d312de050ca2c875121ca3e0c4bb97fb0ea20bb417482df12ea60144be896f0286588c26998091d6620b44b893a712e63a0cb0350e59f6e616ac6ec97f104e6372a7bced32ff625dc4ba962329ee43944a089472f1e25b41cc8ed312ea25dcbfd94f721ca5b6c4b994ef2c4625044a3978f12da284c90980b5300a25f412c837701265fdcaf281af0366035c06c93faa4273b9cbc7896d0e7a1d444b894272bf2160c90987970f3641dc3b8876d218e5bd4a0b96a923fa41f48e68f3b1e7a24bcc5d56dbac463b4c4ba89772ff653dc8728941128e5e3c4b694ef28b21d44b7089732db650f4b1194592dc225ccc7295c2a87b440c7bd98692ffa0e64a1e56dbac463b4c4bb97fb28b225d4b70897329ee43944a089472f1e25b405a896f2f2625fcc02897d29de6254509875112e2509cb6d89772ff625d4b118ed329ee43944a089472f1e25b41cc96231da625d44bb97fb29ee43944a08a13128e5164b7095c30b665e3c4b9896d29de5e4c4bf923d2dea20b427c87d121965ac291ed4592dc2570c7d6923d0b661d444b894270e7a5e3c4b6986929aa476492291bf25921bcca19880131961f5488397a6a86750cca46907d125e522ab6dd1031ef661a4bfe862d223e49f4b6d8fe720c624bc94a8eb5086a21ec2198431090e3dfc819848f1f164d64c038ed912de00c47c280351c760634ab64ed9a1ba431c76c839128664af44c4543d92da5bd4a1e91d9255a1e743cb876f0ed6505aa1ec96d04b25fda95ecf9120f94a5694a897caf1f516439e8751100e46acbc797eb257a4b2c3ce96e122065ff4a1e90390b7a16d48bf87dd258a24bc7ff50e5a9ee) (ReplayFast.packedGroup 6 0x35bca558d7f29f646e46c8969f21966182c8dc72d32365a4ac9fc39523bd48d64bf9047246964f6bd391492f4564ee1ca845323bd64e628f98eeb26f04ec89058b7a05a62da763c1eb12e53b262178ec91d8e10b481992e31ef964d6418927c9d2b440474a9258b2670a5c20c58ffa37e63fac98c0b3253564be0228f78b25b0244a21592b92fa22b440a961cb253436499e592783d6501ac92c4171af5648e8a093f4afaf147ca5a559992fa186440d9134a2ab25cc0f584ef045e49e2c90c1531ef95a6eb4d8977324225fcc8b897d0e5a4fdc8aa961f2b32211c36297d6ad3725dc4be88bf324225fcc8b94b531da54c47c08973229211344be981b2d364ecac90c51f2969647e89783032d21497e37e925ea4cf50241b95903a9325a9c7bf4ead8dee188c934561d92fa187c4398f28aeb3096cbac521f84b2487aac1c8192b05641e1279906a1372c843028b1eac2b035407f515f8fc6457aad8d82f31bd4fde8ff94b6ac83418c9d95675925659d2864c803219163b616198ec9d13054c1159276b23b25f445f862320e959d64be88bf2ce964561ca80470126096491180feb1db63b422694b4a38b25fc35d891b29fd39668978e591ef963b64b998ed31d158fe27f963eb1db63b44bf91c512ee6454c8e897731da25fc8e286c32a623e043d8965712e66454b8286c5072a11dc8a48f791d125904b7893f6b23b64244b998ed12fe4714b82839508ee452436286c32de264747e48e8928ee56c2c8ed25923b201147bc8f872cae4fdaad8cf791f02423ac8ac97731da25fc8e286bb0d8a1b0cba0991512e64dbc4be95992b62205c45f907520c64c04c8e897712fa22fcc76897f20ea418ca988f812ab20e5423b94b5229214647bc8e8924b2496cb8e803f1d360c44b0a912f213644842758ec52c3964768aa88472fad471632591c4a76f4f1474353c18426086c10351c5a38a64544b998ed12fe4f04a7f9705121a587c8b2882722e64edc498991ca46b24cc8b9570583ce5c1291bd237140248d2b1fc2a32d796476c8e94b4a5c701dc97153c1b1da64544bf93c10f6254c4b2b922d0e1a4ea4515839526de11dc4bb856b12fe58e43ac88b3125a4f648fd92612c7e1e9c8ca51339ef2455cb8253c192e663b44bf9915106245cc496893123b63e149e087ad238a52d4c8ec51d22fe490c4bb839508ee10fc22988b32aee647405e9409272a4774744827b1f964284899971d2d72496c10c8f7d1d5a47540a08e7f039e0734766928eb23b147428c9149049e25dc1ca936f08ee0de49ac8389323a3a247bc8045253656cc7d8990324cd6476b8e96b9066a496474e803f225e3df40a98141323a0fb494681cf039a3b32c8ec141251e07fc8f48429085e39fc06a821724ea26229e0d8ed12fe1ec43d98a2b238a0e544b9991526de11dc1fd83f307fa0ffc40b9173229222b49e095312cae3e049d98e892c8225dcb7893d8a7834f04c8dc6193233213c42251c5b1da64544bf936f12fa566448a961f102e49543d8884f2d2654c44be9599109e5a4cb2b893110da21bc9d48977117e46548e2591792fa22fc30c882520e96456c76894912fd644e12c8972b22344bc08d9690b21f5e8c7bc804520b564360e88f7cae6346fcb98525f8ffa497a8afc7df207215b48af560d92fe1aecb06590ba51a073c0e68988b2135564a99908eb20f598caba5905a9b23df2c81c7a50f4e5a62c80d40906f156c64bf87ad2b61497e49f891124bd5fb681697ecaf470624bd15457a8ae25dac7fcfa10d063f0a9e0d27d2782418c94758fd8dee55d2c7dc6a523994f460f793d0b1f3528cc7bd4eb302d63a64b6804704b263a2c7ac107254163ce3d3898aa2bf44548af58f183e24beac77c2c3286963b6161851f2969610e3ab96569cb301dc72c50f5a26a43d489c541b82364a12bf8c1eb09f2417a73ac86d10de39d2bacc4f32eb160960fc9170a77724ac9dd544392e613dc0ae91a4a7e713dcb5e554192e613dcaa057d18dee5b8496358bdb17a25caadecbd52b7a60caa51d315302e528cbcf50df92da040486f51e9845647a2a2dc62928b563a64b683a32fed62b6681945f26da553c7fd98aca26744cc8bd8e9d22f151f64b6804709f23adc0498fcb24455e8e0c38f78a3d30504890585baf4a6322789c6ad222a3c4c78b91cd30b5490e35d86f722fd5f5eb7897d6af231d4445588152f2147fe290894912fd54ce4179532a9ff492451a92469fff25b405a896d04b2024c1cc9566a2ff4b1c500924ea57b3004812556d8eb26232c59d8b312f962367db988cadff252441988352dfd4c9eb1393269d6b1ecc3d88fb71d693ed60be8fb4a52b1ecc3d88fb725295ac66858ca72d613b6672f8f7ca6b30e041c69710a9035e846878d2329013ad647b88f311294a5647b88f32415522e7138e251c52523a769ccd52f395b26b648ed2a91b25fc1de84f520bd57868f28c9cb05360a44be5859b0b222527c8d3c51f225782affd5ff24c15e3ebc78978af4f0afcc0d510792f232c48f2924ab1970e041c88376a86752c47c59688a5935c0498c518bade2462a922c399286152fe15f94bea9bf0924a6f54d5873202d4b8856b199766122813c93f0df2493a74cc4df1d31424e8499026a1f3022487c50cba9224d92bc7d0452f1d48f69ba940925e143ce4bc880721e5)) (q (ReplayFast.packedGroup 6 0x365cbe752b78f3a4ada72bce631cae49da8a2d0c7100e4514b8859c584fe4a5ace1d36f25a1670611581c325194ba611592e8aea7050c27196632ea566fe9b796d89f573464a488faab2bf14741cd837aa1ff2be4584896d21fe544c5d28ba72932657cc43563d9ade58f2cdec6bb122e4952a59d543296558f66bd91292c79557e1f8813f07de4a9c72e955eb3773ec4a874f998a323e62a9ac97b070a01cccdc9535254a3984a9659b992f60e1403992d0acb709e4b2d59b792f2160c4699076afcf25e446697e6b36b09f494859b392f6135c96851cb92e607ac8e559b183d65a441035921a212475401f9920b35f475471d8fc2b35b48bc50a922cb35725bc124814329be271c9415961b2c22262c7fd8ff3353271c94559a7905a0f0c46691b6b34b0d2495259a3870a5c2acd0d7410d7645344b9599f915625daccec4e323755d2e40e9776b1f363e4ba55373a6e625fab01d6031ef1666e03992f2a10f23348435999a3fe25d2a37c64b28dd665e688934328c24d2c9a9909329d24c6cccacd951b0656acafd9993a1c6348acc8d16909ae4952cc7c4f9066966368b489172f0d662e455916cb313605c90c974ab30f19644ba52bf972225c44b78b7d24324afab7dc8d72df566167e4873d0671660e4b6810707264852c9ac645326939be4b9912f1efa4484737957eb3031b0c81b597f92ea1aec9b5597db19a60cacbdd34b315965e6690954eb2ef093c03e8200ab031aecac0597584b2437acb9c2fd2d21408e724926a9e5b418c7969022a427484c7be597183864e0c819996f80f254d29d1c17f274565b60e1815323a965ae0a99052a1f325b408090f8a7e305fc9f88970b2d3474c484568592f20e8cb425275848e49d2cb3c97102fe11dcc84596592da25cc04982592672559acb1c249225e396409e9120a41335ec6b88d7f2d3e365c904590fb21e25fa90fc97108ee011c90f59619466225ac7cd32312e22e4c5cd98f8b2bf1a540e88970b2bb02f41b8595b92de11740a1938302fe4a029d1c45d274565663ff8976b2af25b47bc92230086394acaad11f116649faca9d147225565461ca82a32d7160f6c1e897ca86f5704baf8976acbf418c1278fb10cd2489ac18d8312286597ca1b58cdae024c8c5cd98173199653e1e983d12811551e27f91492f5e551aca6cd9529f74c6ca7d594b8a46147c8b94fd792de19047eb5949a2925ebc9ba5669a29259a49ba594790a235eaab0c96f038e00c4c4258758fe261d43fb9560b28b0e648ef54558c365152af2c96d07324dd41b3808f2bc9650e8a49132a8db25b4080946cb2832f8caa85693900e16f43ee4eab92da02347555281a50225ba865c0712af552ae4b68b0b29a64c5ac8dc97d0776450ca3851138baa4faa899d217226541ee64d9106a9f74c84a7d94e923fe4072935c97924e227848345915860e3e52c86d5a1067225e47e488cd10cd529603a929caacb2e945d3956512de48644b894a532194ce64b98153240546768ed89730126458aa51d409070a0dcac82c9790ea22334c825703a3862282a6cc33b218e4b2aa6fd4df12dd64f68ee896ca9c325bc12494e0b213071c01f9108b20b25e439e8807259563b64bb8751223e1174b62593b87325c42987cbcd12e62f8c87e930ead372be44b68b0b29a64c1ac26cbcd12e62f8c87e984cafaf0b0cbeb5675acea25f29fbc977117e57fac87c4f720bd5f5ebeb897f321e1aec37b93f7238a1ec43d993dd258e5f5c4bf990f27ee47143d987b127ba1aec37b80bd2486493c4b691bf008e3f944b9593fa7ba490ac87d90f31d225cac87d90f089a64fac87c977321e5f5c9fb8973181a43f45e6932917c64cb4b4d9705327637244bf98ed08ee641432593a9321224cc498892d1a065e9c1ca9149327a50247bc88b319363e0402294d92536510492f9577202a5c0c8808fb12e022df49e28cb31f924c8ca51933728ee4d245ed953f2e32423c888983323ba4e54b138ca5209e43348ce8cbb15f23e2ca48979d1d0e4cf4c6e8d0f1a464ce4a0489331a0628d4a988d2b2bf63e9cc8a5339a9fe4ce4831926b0d621a9c3579195227a41eac84d69b2fae4fdc4b9970512fe63b4bd391491ef23e04413990922e5641621f993eb1e71e94c79590fad3663b4c87897302ba5c1423b97a7229264f4b1f84ff28123de420f8421279264127edd1e91cb1643e9fb89732d365c14c9d98ed2e8207a49f591bf0e0e5e9cc874e9988b614641268e98aaf7050cabd593bb2761134c9f592f828207fac9dc0bd327625b40238eb712e564eebeb897f2d36175cc9d89732e0a25dcc84d08f1f0e1b0ca988973321251dc7e48395229264bcb81593ba7ee5f5c2eb85d5246a02f41ca950319da25cc60690fd179a2be4b80932326922f645f18bef180a4444b4d970531da5e9c64d962722923de4a208b7d29465c64c198ca5233a5e84994932b202a3304999979d1a06343c9a1897712fe11dcc9d88b324be011494d8fb129b2411c8b9892d126234ac5008dc90c9641ccabb86f519663f6cad99259278a32ec7e482951d0e51dc9b696572bf6516c7d3993f087e6454a7f933920c6050481b926b1efa44247c591130d5e44f43fd907ab22b35ec1ca950319da34ac515837901ae2c7cc8a8b092a26406cb94930d260a517c9b0954f2012360c9a8991b1ad6) (q (ReplayFast.packedGroup 6 0x188c40e8845218a3d942da93b09ed720744a189091ed64eb44ba4f5992ea1bdc32589491e293d967af87cb0da63d947ac904aa18b25d486288ad103a2524bbb91d7216e25e4b0c89730dee1aec83991bf12921bdc35d87b10f66470c7838ee92fa241cc8bf80bd0d0225b4ae68fe49e0f3dec7839592ac3343144a4881d2eee1aec3d887b32386188cb0c944d1e0e564a862c7ad0f621ecc3118817218a148c4ba86bb0dee4f74cf6994b22fe4b1c927897323b625b48df964b01260e64c9d919d242a0cec1c48e611efa08ac93b8fa12c3251347838f0127ed43164bb88bf102e245c311872d108a43141c487b1296e0e144bc90b1230242542b5856d2d164ec479586d30dee25d2862c977296e5bcc4bc896d218a55644ba50c5aa624314d1b8970a16325dc39688bf0b6a1ee49d8856d296e42c2d1bc97512ee5f5cabb8978b46b15ac9fb576592fe205cbb2571ba2fe25b2a9dd53b12e63e24b8d8f7ca58b16d49625579aaf225e27a5c8291e9568ce4b891d513464202d18c1eb224168be4bf851b25b55eaea4c97ab2ac968b632589749d63190c41388cf11393af675e8eb0b4572074d154e7d9cfa05547be552b92f60e14a955a2b922e491ad14c38532dd671688e99c4b44f396cc8d55e3859a578ad12cfa12db9688e3ce9048b4430b0c99d57859ef2485cbc25465a17a3de282cd27d20b25192d0fd169094a4952d0ec84d1af5686eba4962314226422d0cc97102fa0964020921ca3eb25fc26883bd321d51a6a799468b32b33dc688934328c24d2ccca91f4b42f209c4668894b0cb61948d25a159dd63b9ca7ac827119a53d2d09d54f3423438c68f5a0fa95225bad06d7410d7652a2c6ac08b31a961164bf984522cd682e4be83bd338b25f47be914333896826c40975eb40f032406792d0b40b25bc9ee9264b17b418c83a4ec79d8e62f2d01c9491f3a51bad00c4ff2dd567fe4b8858511ae4152cfec24f211967ee4bc829533a23a84b8e89729f3723547cd59f992fe0f3c28f9872b2df40cccb78f7cb3ef3bc47769063028651344be59f58a3a67d27cdc80b1f35542e4b884712a1567ce11799f2a19f25fc28f90ceb3eb0e5c91559f3885a419aa54c249295147de8fb864b0cae25c44b7974908ba3ce44bd84e3070a4fe2cf8c4f922f147de8fb897a9e7325bc09f81c3250147de325865712e20e14a4a8e2932b558264bf95312c115d164bf908322c95ef6b8097bcaa27544cba2896eb1bf637c4bf52619df63be4a698ed512d93c9e87e8972a53b0f6c25a83d928124a749ba8f2725f54a7628f94b7253954564be872d2a294a7694e89790ea24982a8ac8bf2a2a425294ec51f296e25e43d887b311e60f0c4be979112e95ee69788972a4c349841ed83d928120f0c4be84b50a3e0dcc9bb83852f7201fc94e8f27812225ca930c3db07b2502428f9261078625f428f88f30f6652d43d889792f2225d2930c37326ee0f0c4be872d24c20e149bb83c312fa1cb448a8f272a2a0f644b793e3070a4ddc1e1897d0e5a2454793882d23ee25bc79c8fb133e149864559260aa2b25f445f856d2a2967c67de98c2a8073dec2be9402b19b52dc4bc4fb39f662e949a4955316fe2df44e58ba69e5b25c44b781cb0d65456e4b7915b031d3fce7d88ff2a2bf457c4b758c7861e631a789c6a91e255f56bea8972b0ab61544b95921b24225c2797cf2f1e59556e0f5955ab2a73edcca95007a00e6332cbed00732f956c6ad8897eaf1f3bd4bc74ec392563b0a8cdc1e923355f9e77397e6a22725d43829112a33b24cc8ce59358d8664d2c84d90912e165d6cba896ca94b07c4a52596db2da25c2a1bc2c3286d65de37b9976ac7f11fcb1f5243a48625d2bf8d7f112fd429e853897ead535aa44be57e9afd225ea96ed2dd12fd409e8138974ab87570c4bd55dfabbe4822872d0e512fd3d2e3d58f4aaf271eb4bc959ef87ae07ccaa4524792fe49545169246b35b66b44ba50dba1b625facc0c65133014e8e9d1896ea4bf230492f5705878e5c1291bd23712d951061629440b3db47fc78a517fa2fe25d2a99c7b12a654c7e0f4931ea9970b24a6555b5ab6a25faa5fc3d5297d5fae3d797ea9f573eac68b5989b31263e2b08d61112fd44167758ef112fe24cc88259eb9c523894ab253999c5e38acab2537d92de4df49cc8f78b3d325c416d82d9052a4e0c94c55d9904e25f4baf9815122a1984c1e884710925764b2853fd91864ff2cf3c03b020603facf2c24f292d5efe46697beb3c745a448b97712af95e464669790b3c313f42789652b3bf414cb8e519b8122466aa59d28f296649fac1fd1d3307d5a3eb4789749f9f2074cc54e359d2238d47e759dda4b638f492c564b92da024cb2559db903a5d929c3d38712dd67664be8817122e4ef2bfad7f512ed675e40b9610b3ab476c40b8908afa325d432597d0b3a7247c492898aa57f588c44e59cfb39e25eabded7bd257d3a3e74799d09d8b3b141a193aa9cfb4754cd78e7cb3a325e483489a324b553fea7f897eb18f4dbc18698c72269673e26b81eb339b25ec03e92d1254a558c74e8e58ae6b5cd44ba57cf9b223724be759cba6ea59dace4c2c333453e56b48913f2ca63e52ce3c97b00fa4e04968972192fa2074cc84e419c825c829eccfb71ef65bc4b2b93d8ac7b25f46b4963cad3f35ec6b8969f1afe) (ReplayFast.packedGroup 6 0x4cdcbce8cd5197e326cb1357db92565f6ad64c72d12ed6b1e098814f07b64aa2d62c39528616b0e68194a0b58343f4b945a1199de25ec9b19a10b3b325f448b881733b23dfc50d95f0b57f25b42be870724754eb69d692cab57b524c4b858d5845a0d24c6a5abb8a3e44da788d4231e216ae64ba894908a20b341659a4312e55ab603e96acb56f25e417f925a9c7b38f472390dcb56b388c70d8e1f12fe4504d215ab389ae147c1e784c2b14f3a1cc5395d3261955c64b8804708fe55c2d58c47f1fb16abe25995c129696ab68c988972b823f62a46c97f09a652328c7c815231d6aaeaac99171ef56aa61659375281201cc9785aa790b221749574f9989c2092c1c18f98b54b25f448a96a8af5b0f6cbd6514d84924532b81c8b3119a5c0a8a5c07d22956a8e4ba86530d865f22d02c96f1dd63b9c45f856b34096a8605e922cb53f230c45288a0b53b25b41cc9214b53757041bc5a99846225cad4bcd170fe23462a83ccb32a0d6a564bf87ad2c193f0ecd48fc2b5274ccc64d9626aa0f58a4a834f6b9c520a547b5598bab82662c4bb584d92ee6104b96984caa0f32fca835a9183ca548aca6d5ab32995fc626997f0ac7b35ec9a5963cb51f00ec07f5a8d84ba48aad45c103007a03fa8b8c97322e244bcd44c2ff32e53f664bc83951fb1583eb078976b50f040c01880eab50b0e641b8568792f20e74b435a8392f20a6c1609258b50325c45c8921934ad4b36a9f91109cef25f473b92272b1a4b32d3fd1db095a4942b49c7e52d2569f61c4942ab4f7459c4f6905eaf7b5ef480d5a79afa269e2baed75d12e569e627c9850b4ef25cc0458e5524f169d6be88970b4e7195c46788a0ae5725f4b95872912ed69c63c396c4b4df508c7bf516dab82447c220916caedf5dbc4be5a6db31e4e72d35c8172b014f461eb93d0a66b0e149335333a6664cd4ae98cbeb4cf147cd335a69a9f252d2d30c39d016a6982b7dc73d2df560b6c168f78b4cf431cd2c598f8746024c14d998eb4cb5c0498c5a638a2e146c4c45a61a8ce0dc2acac047073a5652d2fc3eb07e24a02d2ec101011203faab8c97102ba55c2d2dc97d0e5221c493956a3ad4660caa1ad5c10ea250d44bc5a59a6ea477a749ce931d3a0cfab9dd73b12f1695e5cd9816a4e749cc4be5a5583d625cad29cd8b22520f844be5a5192f63eec953502f8a3e40bad27c4e323d16936a3399a2acf30a54b3c58ad9c5a38bc714897d09a2682abb4d4072ed15d6628d97589ff7340c6778cf71a22664c9a394a11ff656ac9a698acb4970b0c4bb9a499292209cb965673ace625f2d23c1e50d2a25bad22c2572a5d690e4bf851f273a40bad20c8651466218ad1fcbef180968f64408883131568ee45589769fd725e465891e51fd5395672a8e6306755696ad2897cabef234cafb5779922a5de27b1c2c31ec542c64a490b0b4733edcb78975eaf575a9cbd55a37a282481aba5c9492e955a2e4bc897132ce0b0cbd98f7ca1633edc7a153f7a2d25dc4968508b915a422a85bc8ad216d3c064be891530794f7627a95b6ab4b418cad28a3124dd5136439862b2171564eb118477216d57368ed84f924a95f460a981c334653c1e4bc875131755866817897eb44715e4d114e7da8425072a21c84b24d955064b9815d335e5504a218e551cf95a1e4bc829d2d0d412e4a4897ea75b3c34957589f823a037a9e6c1572799636e13c98daa01718a48055767905a10f4bb358eb840a08248b498ea9ec757047b1553daa7a48127b2d6f11f9d63164bc8cb329624cda939d263140a49ba80fd30321fa407a8d2d1a524e639549c14e5792e268cc72b9382a47748ec4b65253926a1c344659252b45768ac4bf5269931624849de5643ac46590a7a1d147342d5ece75099d09e830e54c28566ba3b659aa7a2c657119e2252967d0471ef61ce4967876b235557deafb89709ebb45a426994fe9ecf1bdc03e9762aebb054cbae5921a76a648282ec4d109f2130a79ec27d2f4d63ee13d98daa0af415cc7d4f3f84f65b1ab08c97f104e5842bc0c1332f013d8ec338976aa9304ecaa44f17ac462334ad94f5392f613449fc59a592f601e4cd2592db25a25ca7afc62334095c1e4b981572e0d5d46ba89728a3f725d43259242aa775c04c365751aea254eac9fd93f12e965366c1934d32996136c36984cac7b360cb1e5457a28621d4b724f1fa18e5c42ce2d11d338a38b4cb74f239e463c7c8c04f6ba0a60d0281ec4f5207950be4be83bd285e4a3a7accf590d7625d27acc9771eb21d444bc872d122e188c40e8845218a25d437b988b2fc202f47b589751292431440e88472b013dae85b851f34413d664bb872d122e188c40e8845218a3d647b5945732b21ff43fd91fb12ee515c3fd87fd122e43147b5872d0c46207442287711ebe3d4c78b881d218a245c7b186230dfe19e432589749ec7262c7b18909129225d27a9c72d0c4621147af87711ea63cfc79e86230b6a1b4c37b89749e7b3dfc4418f3d232a1bfc33c864b12e947ee8fd8fb120ba245c8628f6b0e5a188c40e88451ece3d747a28f4120e53d764c58f5d2f6625d282ec9750dee192c4a495812f661b4c8398f631eba41748ca82491e8649a279fcf5f1ea63d9c79f98c52329515e48b90c512ee3dac3968623103a2114a0f94571ea63d9479f8f7f0b6a627a7b2c72d122e)))) (q (q (ReplayFast.packedGroup 6 0x44448128c0f0dee61e2a83d879266e60cc86c9507194a5e8465d933f1d0e33dc6888d232bf63e9c8058f79008a44047ec92591af60a547ed99eb060e4c1cc8f99b1261a46f4982927d1f42212c9e191cb1b1a0cc4192898932f6419c1fa8d6aa0170e54bd3829b04f65bf6cee8fdaa3c35f8c4b680bd25f60e54ae0950306f217542eb9047296a147c8ae95152882280490d89772de2197c3ab9509049e3e144bd84a509626abc27c947523c25f8c4b680bd25f60e54ae0950319da0de4a5a851f22ba3034584900d26464d242ea85d7208e51b4c7c8bdb30da2f5c8f3911117c65bf4c1995072f42326c800932b202a6a4c86c9515292625dc90d8757311a5bc432f86c31f0a289c4bd85170a3612942589aaf172634ac57c94752252402c48a872d2d3a340c6879343261e51044bb838109f20e548a481431ef25644bd3829b007e3a4c1fd97df301a06c4940530f97c62dfc6ce900d1ad25edcbb7926328c23b545e6930f309a6874a92997aa3c325f48a481431ef25644bd3803f04f644bcbef820b036206ac8f050b19096211297dd7e312da17542eb897925f6252446690b11de262344bb50b1a5f65f8c4b695150baa25dc4a489791e86192c4b79749228e5b1488f90b1300a54cc4be897b09a23ce41c299a52b4e0924a475aab8a3e3e144b99aab0a3e25dc7c289732cee25ec94e96af12da07ac261909726ea07f4bdc5097872e3e144b9967712f63bc428f897712f20dcc1c4838703f6425ad55d14934b1478606d93faacef59dca009aa8a5f75f8c4b680bd0a3e25dc4bc92fb2cae54cc4bd95212cee25e4a99897b070a147c8f093e909ae01f41ed95b7063e4a9284bd29d0a3e5ccc84b9aab099225bcb29817f21a759848699280a5f73bc497d973312e54bee4be97e312da25e44bb85d512925e428f0d37527d2478497d5515afc625b42ea85d7208e280405e897128da25e42c293852a2a25244b896471e8954564bc851f12ee1d3ca99973b12f6431ca90538592e228042ea965727ca67faa36c3953496486ca5a851f2e5a25da738c97924b2483c14d8e7102fa3de2915c25f09e6146c915559192f2519c4a480bd12de51047bc97a7053609ec92c962324164a5432f97492b22595cabd946d0492050c06d9384af4b4e0c9428f7cab4f25ec1a295a6b4430e64a905415b2b25bca9dcd2cf2965441e8839644a22f4d8c88b5209a6a24822855c51f22d2245485584c2af0b4f8cbc257e3afc625e49dc897712e650544b8973321aa25f27f3c3852de550564b993b90a3e02f4bbf94012e0e5adc9ba59b5b36a25f29dcd3b9282a25c2cb2cf8727394ee64a4882727715056bf18979119a209c4b984f928ea63940f59414afc725cc04984f928ea02f41d197e30bae1754c9c996512ee09640239a8b01fe04047f389733336638cd2684b32e0d3f9e4bd8fe7096607ccd104fe7808e252482383a312e6024c99c920328263df47d09163052a3f9cbd28341311a3a84a8a57e392e602f475b993932c95456b1192709ed738bc7b55965904e25c44a4972d12ed3ade4b680471d6d51d6a3a80bd12da24ccb5b897303d623bc4768a3523b60e64b3f99651f9225c49dc851f2e6664e4a6a94312a2a6964bbf897d12f20e244b7818307b66024bf189772b82600c46b8fa1289a5e3ca9b53b9ae5a25daa8ac39912e623bcb99993929aa50c44be8979071225ec4bb98032a294b3e74f92aaa8f707aca3d56c38fe25b0aa3ad47512f217544768a35119a4b3c7db93b9259e51d44bc85d51f6e23344b988ed146a147cba688a112ee22acb99897ca773482c4bb52cfa8ea25e446685d50bae23bc4768a351de21ce43ae89772a664b3c9dc88a130d247dc4be5475926617542eb897311ca476c05e839528ea5e64b74851f0962448c32b864b12e225bcba49ad512ed448e4b983952f3223b451a89770eae5cb4891920b340625c44be885512de3a0ca3b90bd12f551d64bb80bd12e624ccb2b8f8528ea12cc85e897b11da23c42ea851f1f6e45fc12785170a36129425883951402175c47788e5146a24c48ed988d2e5a216442b8847118625c4b6e90632b8a57041bc8381071255d489c92b924024dbcc0d92ab25223ae4cd89027327e61d44b7990d288260e2ae2c0bd12e6595c7c29475096642f44bd85d50bae571403f88ef11da23c451a851f09661294c469a032bb23edc42b896f2af645fc36696dcab8b595c7c283950baa175c47788ed11ca28d405e95c5229225caae2d89728ce147c25883792b8a680c1c4897112de44e4a20936f303d6b56a208ef135aa5d1c9c5897d20c66b4ad6acf87072a42f4b75897b1f9251dad69c8ab29a155d6831807f0d9a55d285ec3952a0642f4a335475872a25ccb749a2183ea625ab74c5d50bae23bc47680bd2a420dc44bd95c112ee5ba4d109a4b340657644b8896f1d064524a3356e9817a24cc4bb83712b8254844bd85d511de23b44728a3523b625e4a9996571f0a53d4d2c96e925e23f2403f89791f6e2334450947523555e664778a35096607cc0fa9521312e25ecbcc8976b51f25cc0498259267269dc8199a8f1ef965964b6839932c96b4628f91ff23896b3e8df93eab59b20b44139618b353192c4a49242aae325c423f815d2ae2096402399a8b5972e4c7d9900131522f6c995970130da2f5c8f39111265e) (ReplayFast.packedGroup 6 0x2f648be897309f207ac85a8e4d237e1c1c382870d17c642844b898a902fe4f9ca9f9719181a45fc6ce94f5112e3ad481289791966447c7ad8f692c460e548f19a7729624cec258917b03d6516c4b8517ba2f600fcad998ff1c8667dc9c3533b96fe554c9a48bd9315254fc800932b265e2f544b88be303d643f4695933b28ce326c8cd992d19da5c04c369480a14325cc0f587ad09f245f47c28ee912ea470c47d88f30f661ec4850897312ea1ec43d988f31dd26aac4bb50a192f20e54850946734960244751897130aa0b64c8450a192f23edcbf1933b0a3e53e4be491bf214139367db922ca16b570493e897303d61eb48be88fb12ea1ec43d98fb723865f8c47990171dd242d4252851f0a36145ca7c97c9237e25c4726839522ba25dc94a962322f600fcad998ff060e0c0ccfb99b09c9b3ba44bc9aab12ed42d685a8976a1430e54850897103d6588cc84917aa14362344bb517d92e623cc47d89752fc61ec43d98fb722fa49f4bbd91c3202e3e14774943911ee1eb49ca8977355625e41ca97c921424a54b1197591c9a519ca1b8e4b317225f2726d62312f26a849ca84f9202e3e14774917b321200fccee8e332b6663fc14d8f791c865b74cfb8e4d1c964e1cad0915524f23cbc7689596a2f74f9c4bc84f922f667c4b3c97b2a1434f9c27c8979072a69dc161817f214245eccf882952d156aae4669791311a5ccc4be4e4f9c9e38cc7bc527d92ee49f43d988f311f625d43d889732872470c47b87ad14566aacbf18fb731b23e14ae0944309f23e149d195c12fc63edcc6c84f91f0a53d4bc8851f26b24a749ba940108aa1104224897d29760244c4a9163072e60449ca96532f923e7c8ea53a392f20e5415f82c5052a5baaa21d443274638ac27c97e3072a51b415f82c52dd625c416c82db272a4e0c89e53a392f253d4bc89811274625f2a21d5c12fc63edcc6c8f8528865704bf198d91f0a0b0ca369467112e25c488f97a5285612cca7c9445237e4e0c7be903100623e84c4c544392f253d4bc89375280211544be9445291e6042d55daab28da486c94a88cd12f225c4a2083951f6e510cc4a96232fc66364bfe8f8534d252d41bc9503237e12cc25884ad0a360e241c0897329b645247bc5aab9f6e25e43a894f53022147c9ac977f355545f68ee8970a27b054c9454f9f9f424162c08c9710e0e67fabd2d467057e51041ca84f92dd64e7497894ad059e0b6c06a80db2f49536e4bc839534ee25cc14d97a71e7e5c74ce899dd26de536a93ec8fb12ea1ec43d98fb72fc623cc4b997c912e261fc8df80bb01723e14a048f1509f2470c47788f714565dec36798c324fa6044b7398951f42146c1b6836f252a588c466884b31fe25e47cf803f22e26742a6dd4db1efa44f40a9813f256245f47d88ebb270d60564669814a5eb056497a543991ee23ec47987ad0f661ec4a1c89752aee25daa1cc979287225da8e1d1c312f25c0c3a88976ae071ecc3d8896f238625e447b88f32e0625da8e1c96f12ee1eb43d887b311e623ec47b9439a43650e48e188b32b824d543a89aaf2de2482cc8b962330f2145c28d84a5095a12c490d95c712ea3e148e1839512e64524c74993f22fe5f8c8f4824f359e402ca048f7906f201141c0966f2b6645ec1838e492d2e689494558799d6225c27fbd0632ce541ee83d8976af132c843038b1e9e6b1bdcbf0501992e265bccb88259236a00ec80c52d3a5a625ba755c96d073a3aaa830c3bb20c23cd4bc4535d8b864d747fb52af92f241f44c588c9255d541e7d1962312e24a2c4e39642b1ff25c48df8fa131fd510e4be95ef0c36245c4559442a1ff3a0ca335481ac4e4ccc86c933d197e3354a40531988ba4f8c22b56fd83d647a2b68c18334b155f603e84d703de55f274dd6f128dd51d6a3789769d5725b40238eaaa7a7388470c982f21954786ae08751334625e2958d2b112ed63e64539204afc75f8c4b9551588d66452b18c97d115658c297dc4f32ca55f8ebf1896d25f625dc90d95150baa175cc7c9a0312de47841c2897b27a65f8c4b691e1070a25ec1c4951525f6486c2ea85d731f225dcd01896f2882411c27c8949072a280425984b1094a0d94a3a91491ef23e1cbd3829b2cae3edca7a988d2a124dbcce888972ebe588c1278e9b223e25f4cee900b12365e4cbfe971d2d72536c7be913d027e5b449c353d3a96a4f4c4a48f851d0654c4aec53d3a292519a8f0c0bd2fc625b497d85d50bae545490d98f912ee680c4b7839528560de425984b128b551d625884b32fc625b497d921b0baa175cc7c8977340625bca8a8f8502f63a0c9c5965712fa418c39099e3115659caa2dd3cd2292519a90dc51f296d63e627c97e3161240349919349200202f44b685d50bae411c97d946d31f22f6c9958b93072a54546958af914025704d5794b524360de4a81851f0962129428d8517070225ec6768d9d181a25dc64d915d202a5bc43ab8a2719663e14361865f311a542490296231196093ca2d97e312da280405e92fb072a570490d94b50a3e17541bc89772de2197c3ab9509049e175cc46962322ba540c4bd83810a2e146c25284b1355e5454823947528824784cd4866b322e64d4b8b8fa110964524b4893d31f3e6adcb7e545b92de2df4cd4945b322e497c37a931923d2478c87f91492866621ca838bd723ce)) (q (ReplayFast.packedGroup 6 0x45cc8ed8847125a215c42c98911b1a3c049e28d7b262e5e7c5ea8beb2546505c769933d325e3eccd1f911119662be49918b9b262e5e7c5ea8beb2546505cc9a90e90cd619946b58b7d174e5184aa89197194e610467c8cbb1eb564bea98961f1eba35aca30934b26a6424ca74931b1b2a360cad595fb1a46343ca2c8ced1e8201f4c974f5bb1ba3444cbd502591961bd48f18af91a5632cc4138d9d237e4e54d5097e32cae540c6e4917319da215cc4890d9326a43a499e866b0cca35aca308b7d174e554498494172a013ad6b11847711395c662719666a143071c0e18f409c9b211c42792d4a8bb22fca2e50b5a7060d341a99652a58325ec49592c0b46b68d44bb4f5f92de22fc7af586f92fe13d48e74ead9d5a25bad31d973060e44bac8fd111352565cecb9991eb483407ca9f55f59ad233bc4bd945924964cfcd0894611a22664caa795fb2be93e5e7cb87eb0fd23dfad60d28f17aa2fac6818d6919de32cc759985330666b04a0b9841194e6b0c65d954f2f42545c68795ab26da57ead59c4f703d66acad46c3a735193d7e2b58f5e9fc7011c7f1503197c2614ad35c8d70e7a1e527bac97317c643f47b7cbeb25793dc632b922c9ee725147b98f711ede3dd48619a6ab25b60bcb19528fa01a605cbcf967b1d655c9ecf38b9b2f3e6a04baecb7f1d654cce5be8b7f29266a02d5ed31530ba2dfc90c9abd16f94b3699492ccaeb74c2c80f932b2a7e5d6a805c2bf20153fee7fd897ab4f369e44b84e7d8eb239f28d3d9e7234d5e8666b97a0b1bb335cc6e579d99ae5e72b14d62926655f46b148cc0ac4f589c9994f45ac4e3302c19cc0330653ece7d98bd8a9b73ecc5ed50019f6640029a4d34917b1407e9a48bdaa6174d248005513aa264c2a80dd51320354c56a898bd6ae035c0498a5323ae024c8a806d00d26296ab64b88ee91de23bb44679002a0b31afc82c586d917e61b297bd2f7355963ae8fc98eaaa8355044b85007a00e407a830c82d20c1655e27c98e4b3ef3ba4cfb54699de251a2a01d65728054c268039308a38713e48e1517da2fa25d2a83c8cf2a0d48ae1d3922aafb75f6c4bd5ac7830e6b1acc5c2c333155eb60c197acb3af675c4bf502fa05e25faacad59512d95d662419758ac87233cb214f67849e3d9acded9bd12fd4fde48a93f6aa93079caa450b7903a42dacf9c4db33e556a649395a8ac6758cc4bf57bf902a5efaaadc3bd2ab55e3e779978eb3b7676c4bf52f582f64bd279acf3512e966a6cd48974a1f743ec4b65a7bb4f625fa9e6c1e72799494e4a39252b3fb02f4cfe4f4b8eae3d2abf3cee92fcd560e3d59582b3133034b80932326925a14cc49956a9f31ae435b96f0b0db188c9d8872d12562112b68c64b11666582cabd9572da13d7e4b786f71ebd6366c548b931f666364b80986cb3b72524ced553b97263eccc549957181a3f1c888953b31b146361cc918ca59b4cac96656d19f8e5b44888575ba2223f1a966d2cd1f8d5b465ed953ea65b25cc5f190fd265957deafb8970b3cf403499157d5873225ccbea80b501260964cf358d997b62f5c8f35953929220748eb4e7192e62f8c87e9a3eac0f0a747dc598fb31e581acabd00117b64caab42c96d1616534c8d3580b9f662f348008bd92655451e4bc97e7228e23348818894a9835304a044e73a2d2134c86d57a5902e57328e1d1db2c7150e6a1c896d0732470c28f91df28725e948e187ad12da02d41cc897309f2024ca008e732acd4a5674f94b2a38725d447991c30f621ecca7a875112ed470e4ba89772f4a50e44b691c311ee23cc3d987b11f6e4a54b118fa3241a541c4b8980b02ae25cac05c97112da0e64c05897928ce5a1414d9957244639c47e657a591f623cc3d987b1237e25d47db97e32459405e71e8f7ca4fb093c8bf543992ea50e48e188f711f623cc3d687b30f625f8c93e95310cc2405cbd286611e86654c4b9921b0cc23d0c8a3851f2fc625dc33088cd1142447c2bf97bf0ee663647d8897d235641247e490c71d465b44bad9a58af4b25e41ca921b2f4a12cc25884ad094a146c28b934529f24d7c12791bf12e225cca6d836f1e8a38a471797b29e8b02e43d68979072a69dc4b989712a623e048e188f30f661ec49c18f4502a65f44bae9727251a05ec11a823328120a6cce8833f2ae64a3cd1c8976a9b712b425987ad12f20e54d3b89730f6254c433085170a3612c47c09439238623bc47b88f314561ecc4bb96f134724a5444b897d2c46447c74190bd29b625cc741839534ee0afca3396eb012264b48188fc9059e0b6c14a95a124f23e840a99a4127063df47658031250a046408d9a630856512aa6dc37907120e04a6d914912e5536e7bc829b29b63cfccee986eaf4b1984bf197a4af670a54bd991789e8b25c48e1938312f23df401f8f45053642d47bc4f4592f20e5492c8f4512ed42d60bd815721013d16b119294af4b0e547c0935f245a25c44b991bf296a13e415f9437273a25f4741946729e25baca049031052a054cbd2501792ee19847c090170cc23d0cbdf897d2e6625ca80bc9792de25f8c80b921b3472225c7a2897d223e25c426999ab27a600c4af498b329063a7c4b981eb1fb560464b88651302145f632891dca4fb3e1477489752fc650e45bf95532692470c47b88fb11e61eb468187b30f623edc93e8bcd202e) (q (ReplayFast.packedGroup 6 0x1b94baf897d0dc21b8c05e86bb12e65d04a979509217644348e8999d28de482c88f896f2c4600c40a194a925065b4c4bd8e4928ee3f247dc89df24e13b7e76f8979017a25cc36286c32a5e175c82a803112ee680c4b7505592921b8c37286e112e602f476f89792a5e54242eb913112ed680eb789a02a2631b1436189492de25d7cd01910d12fa447ccd5552f92da0e74acd4edf92921b0c36286e51e853b8ecd5897cb33b09244b7946f12e93f064b680931f814ece7dd971ca2eb25bc22e9174b04b45247bc596bb0ba538c98a551fac46234c4b8825902ba00ec7e14f9d9f3a547ab19c97f03d658ca885c38522595a1e4bc8e231c42519cb43541392e6024ca0989cf2a3551d6ae09474acf75d048df922cae035c04c0b979f2cf6699288dc9750cae446aa0dd38328363df29dad62322113f0e7e18970a10b2e4c759518fa2d2245c8b35a2db45a463a96ad9c70a46147c28e851913c6111c229844d25aa42149da91bf12e225ec4ba957712f20e54459882700fa0e144b998e92292648494f92a5214a4dbc8b491bb2b32418c88597410d8a65ac4b98157304a4e2acb5d96b27663e1cd4191d927b1442e4bd838500fa25d4abb8979276a46fcc9090a512e245241ca8827221602ecabb8979358a25ea885c97d253e4a94b38936f237659ac9239063067e0a6c9d9596b9c3a6402c90d92112e14ed64b9897b12ea55dc1c2807d12e225e4325882731d245249da91d9007e0114cb586c30d8a4f647c3910b27663de48318131333a3b8a9dac9752aee45244bd838500fa25c44bc8395104e6a0c88493b5253e4a94852936f2376418c9d98e1b32013b8e82992a4b2d76a84d625085a5aa25ecce389752aee25e43258523210a1d5c3ac908f32d625d438399c912d965aed509ac4a5ab671c4ba957712f20e54223882713c6146428e85232fae25c44b990850eae1d64847994b23b624cc96a91bf0e0e25b40498fcb32d63b8c76f952eb2d725d44b9870712da024c8df8979072a65ac05a9a8b22614b56ce3882712ea148cabb89792fae25c484287570eb2423cca5893323b6233c4b983950c96113422984471166278c28c851d27d641cccbf914925aa4764970905520fe1994b2b8fa120ea25b404980431f963de48ab97dca5ab093cabb89790c965f5c4b890850eae1d648479aa112e622cc4139a832b663a54d3192d50d2a199481b90752cae54c47ae896d1fca566c86e90f91356095c7ed8f7d042a05049468ec91d794b568479aa123b625c44678973104e4b547268fa10c5a3c04b2b95311eba25b4acd90dd21f255fc7be9157028264c40689906a263010c4b99157226249e4d5b9690b2d746fc38397f6b38f671c3258974b43f5ca4ab29852b0cb62c4951983321fa40c29c0c38527013ad6c0b94eb251d53f680494fd2a2d42261ca8e29052a677ac90c349068a64828e9d1d321864952d1fd85329d6406ace3d9c7126668fc4bd94ef1166209c44b87592b8244347588971211225e475a839530ca0da44ba908f3542687c8df807d254a0c9c195832912e66774cb55865a11225e41ca9a3f12f653bc4598827112e5704a81596bb2d66192d5bdab712f1671ed1f897b29de22cc41388972b8242244bc8395338e540ad5bc295356d671e4b99a3f12f6438c8448979072a340c6778827116653bc44e88cb112e1d64ae08d2b221a48147588971172640046598d9d181a0da44ba908f017a67b479a86fd0dea01f45e68af921fa3eccc7499a326464cac5848be31ce22e6c888932f3526436499e900b12fa35a4ce391292ce24fdc485916906920d149b79699278a641cab297892b4a605c98b9a1d17aa614c5f597292546329cc209417197663747fd8c9b2495671e5e6897b00fa093c459882712fa35a4a3099c7108e49b4b7299fb20c619ac39497ab30ee2df46e49ac0b38f25ec4139a1f338e58e495284b3318d402e4bd938109c609f4c83813b281168fea7788b3104e225c3ac910d12ea423c7588971211268fc49987ad22e6687cd3f84b10a2e146c2598973104e1d644ba908f126645ccbf193eb237e5e4cae0897911663ad44ba908f126645ccbf192c7049e63244be8979072a402c8a497c312f200fccee910106620c1ccb99278af873b1c14a925b24b25f0c8b85a3f92ea497ca7788b3104e225c3ac910d211e303444e88cb2b8234ac9028eb112e242244bc8eb5172640046598d9d1a060e54d1f908912f20e54a7788b3104e225cae08eb112e23ad414a925b1d425c744b95a3f92e62f8c99690fd347e389471399eb007e67747d7920f22024bdc14d8c9b163e39246bd9015221263147a499a922fe2f3437a8fb315f2478c7389149264644445cd96f7302e3b4c5ea933d17d64a8c6528cbb1d0e6374687936d2bf63e9c7448b09204a4c5c945985302ae5ca47bc9409249605f4a81945f16fa33b4aa793252012360c90457c3808a5f0a744c259012602d407f4f4992da09647a45a3f91663ac44b8897931d225e41ca88b3104e225c3ac910d12ea423c606889d1d6225c4cd4917f347e2c247d18259012602d476380ff22e640cc8ed8e88b47f5d3c4598eb117262f347d98be3347e40049969111265e6a4c57c93231736497c413889d1196481437a91e3049e44bc4bc83951a06225c3ac910d211e57046958971196636748128ec71b92) (ReplayFast.packedGroup 6 0x57c42da92fd30064ae47bd87fd1e56484430d968aa88725bcb999674ad171bcc36955f1abe225e482293bd119a222491f575daeba614ab3cc97312f659e4903897aacf30f641ed9aa9294568467869a10b36725ec1c2896f117e188c89a807d3365565e2d987af25714e9e16693a69da362bc83d4f2fa8025312d58dab112f154464b78b7d293254429a8d9351a1e348cafd94fd2b56553c6c18d1f26a2342ca7d8cf71b2a3a1caeb90eea4af25fc4999256a31b46344b658c792fe209c4a498c7342a58228aac65f2c11392ec588ebca90f25cca43896cb0ab13e4d55d0a122115206c538cf6a337666cd2659d99dea676275acb9b1d69390ec02933b2b6e3edad15c9493455516eba086bb2e8542060c099aca577476433d81cb22114d7677a8ef927793c8635d897ea90f0964a434e4d97c639344b95301826a4c02785cf0b0bba3c849ae92baa78f39ec9e357d99f4e53f27bad85d1ee93db67b697d8ae0f25cc4b6970728f946964b98f7931ae055c8d29080a44725b49118eab1ef145ee64d9934a38f0b0c8e3533b92925efa7b4ce8731b94eee4be872d2775670e939916933853d6ea0498e2a1ff3aac87f58b592fe1344c5a4e5392da588ca838e952202054c7294e4f87ae393aaa8c1572a0d43a6a0b9504b26b32947ce4e4db0ba3932c97d85d31613dbe5ea8f6ea41306048bf556b922e55aaca6d7eb316d5ad66598ca730823ee465d98dd1a1e4d0cb5a994ca64b5ff47bf545f82ba11fc7e15025858651d2caed95d258d3cf61e58f3ca90f25b41cc897330c6488ca434e89830205fcd0b4f49a8ce52d27ced7d11f3966ce9b799b2a41f303475e4faf92fe54c48e251718a3e5dfacb9c9e328024172be1c7b3238966564bd8cef3329649e4b9809309f2649ac63c8cd2b95464e4bf881733796b0640d95eeaddb07acb7659d99dfa676271fcdcb2fc63722767cecf12fd5fc6bf8897ea6e31d3c9b84e379c6e02d44b64e3792de38dc71f928925066b044e4897d2e92447c40a9192b58325bcd60896f270e071c22e928912ee060488f875132c16b064b8845d11a65d248364e3f9c76391486e506da23e41b44bb4e379c6e38fc86e587792de3de49f194e0b25b64b44bf59fb8a3e0dead5bc70726d62dfcb80500db3ce40345cd8b7f17261c1c9b5596b972225c4b93931732d5405e8b99439121160ee1e183cf307625f2729ce53202d64c64b98be321fa5ea2bf2c51f2fc955fe2698fdaaa0b5414bd055bda1fa56f27cbcf97131539365f58ebda1fa4a8aca6d4612bf66532c32cbcd30c93b2688b954eafef25b41cc97f6a06f47bc6818d0aafbb43744b9555580fa555293cd1bf24f141febf194feb40725bc22e8f38a0ab38b47158e25049e1bdc72c5a91974a2e9cc709a912ac9406eaed9564ad4f197c44b554b838e00fc942557992f20b0cabc4f45994a3d127a1c4d12f0d44c6124814308ba42ee0bf95b8adb75b6c92757b5a92a47dc93e948ea7034e044bd4fd792de1bdc7eb55b7ab6e25f4b998972ab6f56dc4bc875d2f6956de4bd89732b6e42ea999cca7202556de4b984f90a3e0f6c0f995b69ff7492c7fd50bb9f0e5024b3b5a119e124972bdad4392f69445e88b9a109dbf5f5ca20896eae4b25e446b9724b41f11c4b5e53718e424dc2cc3c18b330e25c2aead3d53049550e4b7845d2a855a26b448976a96352c4aea4fb99da63ee4bce532d894a477ab42c9490dca25dcb42976b12e15a1637280bd12e61b1436189492d0a25244bb86e50d8a1b0cb78975f12fa1aec5e69329265a303464d9015341e33b44bd8edf0dc21b8c4b990fd17c65d046ce95092176175c6958f8715f251bc8a4933322624c8c4b7901f2a7e2f54017949322222fac7bc962725464bd474190d9194a3724be88f43241a60a45c997292a96614ab42ceb71e8625e27c7d70135022dfad07c6e50d8a1b0c4a49a0f1e8625e2d07c6e5017a25cc36286c30d765d044a489772de25d7c4be9a0f1d6e5dac4b85a0fa17651bcd0755119d66614a76fcc0d0dca1aec4b990fd179a2f8c36286c312922be44bb96f126662f545f592a31dbe5ca4a8898532a965dac5c95511981a1aec4b990fd17c62f3457c89770d8a1b0cb78933317aa2fac9518edf2e52252437295111f1e5a1436286c32de21aec5e68be3129251bc90c96a7293242ec4b88f7f1616524c930901aad0b25bca49976b12e1406e5be901aa6674c8cb80933326462524b80981716fe5a1485d946e9dbf252436286c312ee5bc4372975f12fa3b7ca888e2d30c21aec5e69323269239c4994932d181a44449978c9b2c4e35ac69597411b3a3294be890132efa5e74c6e905512ee252436286c32de21b94baf897d0dc21b8c4b986bb2e82209c7a1920d28de482c4bc896f10b655c44b694a92a1251dc4bd50559af6209cbf1946f1b9225bca54897b19da539aa88c6bb12921b1436189772de21b94baf897d1dbe25ccba095111efa693c8f4897b22d2134c3d69610aa972524a559a65217651bc5bf55119dbe25cc35d89490d8a1b0c4bb96f10dca5d7c4be974100ee5ce4413999cae4f2e44b9356ffaf56614a7ced4592f423ee6ae98cba9dbf25dc76f89710dca02f436286c312925bc47dc897923a2234c7ce906f2dfe23d447490bb2bf225bc4b6876f0ed60924a88954a9f73252436286c32de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cb45c99a6530ba479c7ba8c9b1e1632ccb7b897928820e54985932b2662589c4b986bb12365734a7391d91f4a39ec32f8661355e3ebca98824f2fc63bf49d7966f1f6e623c7c38fc9273a3a8c8d25aafa3b23c2c4bb932326162dfcb80901f2656326c4b794931292209cb968b9334ca61748f393311eea589c4bc8cb32dee3e94d589441072a25cc35d891b2b9a539c32f86611f5e54c4b379aaf12e625bc74196c3291e4e0c0a98f39243a04fc884911f2c465b2444f9a5f2de24a347c192bab55f25f4aec98c333b65bc4d57906309623e0cb10938b305939ee4bc8fa512de51041ca8949104e5cb44b986bb1236573490596232212496474a93830536022c73d9157280d60b67d6982ca5770834c1656c392e6022c73d982d03ea501a7d2c96f28820e544a489730d76209c48d95cd202e5cb46ce8d032b8234acb04920b286e6584b118859108e25f46b5911f221264246bd8d8d1e724284be28ced21b24cf4a30934b31ee3724a7d8d951b0656acafd8d231a1e516466382cf1f4963de0e281c9072a6254c7b5609857e57041ca894912e61aec413891b2b9a197c33095312c12576474194672dd63e0c7e4988e9e17209c4a486bb1236405c496893112e657344bb972d29ce15fc4fd88cd0ea254cc90598c72b965b149fe8fb72cae50e44579621272660fc83e8fad1e164654b6192b4b1ef5d64cf8d9f12a4642d29c8c96f27224feab10d5312c41684677d9689306d56b66ce8dc929f634acad64efd8baa58842f3938caa7b24b441397892a7a6242a73d1d9231a25cac50d8a129cd6a665fc9a9917ed5a267178e2d29613bce7798ef52d113bee77d8efd2d1168267128e272961603eb11980e9e07032c9fd5a59aa4202e4d2c59dbacf225fcced904d1e0605fc4b790c512f60e14a6a99a912d93c0eb3c897f209a2524781896f030268244bb5aab8bb6177c84059dbacf2676aa76c97b2072565a826d679209a25bc8ec8973231a66a44bf4f0392fe654cba589792b8252d2826c9732cf24134a5b91d912fe245c35d99db12922074d1591c3296a5704a1b998b12ee3c0c32f94ed2a62588cd55897aa09b59e44bf904d225268446958af9264647644b9918d12f216145c98b9b31ee15e46589493122e37244a49a2b17c6690468192bb12f633bc7f390e316126a9c60699a92a7644445bf9a651c9a58a4a0b97f921b24cfc6878d232bf63e9c99d8d692b5658f4aa79ac312ee4794a0e8e8724c246cc65d5aa792f260144bb533ba3ee5efc4bb52bb92921ec43d9979112ed41368ec8973231a25e4b3c897f1f36205cd08858513f615fc2bc89170d762524b1c892d10a2217442f95ef12f60e14826847120b625dc95d9109237e22ac3a8933b038e6a9c8fb91590f361e64a0595a9255d41364bc980512ed4abe95794b9209957be35d87b10f6654c47db95eeb42359e4ced57f9a8b25784c9a5a2b92fe1aecd1558f7b1ee5c02809cc9b2fea404cc6e4f35a0f64d82b3cd67903d625cab5fc97b2ca65afc9c1807906c24a92b3cd67912ed5c1e9cc9886ab874dbcd285465a8125192b3cd679300a25e4ae197072cf260144bc94b5058a0afc9aa8f35102a22acbfc9a111e06225c4a48e6d12e56846b3c8f35300a25e4a5a93552ff23d8c34288ab0e5a68441ca8ff50b2247044b998e71eb225bc7f98e832c1e4ddca7857f9b00a25e47b188c311961a14b1188ab0e5a684449588152cea5fe4c1e935d12e625bc437935b1e063bfc44b960f12822524d3e91952972586405c86f30dae1c1471a92bb25b14d6e455872d34223fd42c891c126b63fcc796960f0ffa4654a5c86f30dae1c1496c55c39e6a1cb4b3c980512f222acbc98f4b2b863c244b685752fd64eecc738972ab873cd4b3c980512f2570cb544f099e123c341ce80b534224ac4ae09220a87f50fc05c98e2ab875e4cc738972ad531cb4495980512f2205445597f9307a630cd2d935d2d52186cae18ee71e0a3c0c77f918b112e232c4a08fc510de16d4a5c85bd20221b5c8ca95fe9f8b25b41ce80b51f8a583aae1d94d205a25b4ae1839d2de93cd679a897b11560e14c409a1126de555279ac97b2cf260144bc88151e6a25ecb3c980512f24764c7180b930aa25ecb3c980512f2638c05c8385288220548ec8973303a50fc74195e90d76245c4a494671ef253c4b96956f1f0e4e5c3db9a3905c63edc30d96dd31fe61fac0ed67912f625cc455981d1e0a3c0ccb0894927dd6156a5a98971ec605ecb11868530aa25ca79ac96f31c602f405d8f352e8625ccb7c916933656076b3c881511566074b3c897b300a25e4c7180b912e6205445591d9296a0e54c4b84f92eb25be47b1817b02ae463cb118685277a4a647c596bf270667a4938581d8d76245c4a4956b1dda3bc430d96dd303a510e4259658a4e30bf493857d99a1e553ccc995fb2fb15d0e4bd974309a250fc1f399b8acf347644b99679296e25e42bc918cacf325ccb3c91d9296e25e48c6857f13f6510c8c68979274e57c489b83d907b66aa499a5137a26e46344bc892b205e503ca1c97e31c864bf4a0e55f1abe20f0cb9f88cd281e1d44a1c97e3102e4efc97e8e42a77f4ec476193beabe324acb3a95f1105a0f641ed914128124bc4c618451087a418c1b980dd01b64e1aaf8c72d125640bca0794392fc6205cadb9aa51ee6) (ReplayFast.packedGroup 6 0x6104809924b1a1e65ec6bd994705462164b2c833522c21b347d693789f1369e47c49a1b1efe585c8b05465a8823cf4741939d28c969de4a4897b1d120e544b9904f31d21aec48d8827202e24b44988be3238633b4a498cb31b3a340c57c9441264669dc0c092090de61bdc37c8c0d16fe5c0480f953f2eb64444d4990d912ee326cb96920b278a5bdc5c988c310b2211c695945934ca62448f18d7b1b1a343c726933d1a463294afd8cbb1f4e3a1c9a58cf71a16347caa7900929fa360c6e495df26ca4d8492598af161202d4d36919d351d69de4a4897b1d120e544b9904f31d21aec48d8827202e470c676949334ee49f4806897719365cb49059a752c46211cc848f0122f2539ca2083951d0647ecb61948f052a3a84751946733a1539ea7394753555539e4a48d2b26464c2c413972d17262e6cc0b901f265654fc99886bb1236405c90588471e02363442c8d7b10ae413c6598e8912e6539c5bf9a651eea6a4cb7b90d91cf63e8c58498a10eb2225c88f85d71f7e3ec4cd558a192922be499188272e5a2e4c5cd9817203e54fcd328f752dee47146e48be31b3a3ebcaf797fd1ad650ccc439459200e6282806caf92646252435d891b104e405c496893117c6413c65989731b3a46fc12c9395204e493c5848c0d23f6403471f85d50bae41fc69586f316fe605c3d889771936407ca9f975b311a5cb49e29111266e230c42c885717265bdc86c98912bde401cc579828b4ef3a24a20894912f60e544b998e90d76246c4139017125a24c48e1865f0c96195c3308faf2a625f8c9c99a770cbe25244bd86611f5e5f8c35d89731d1263a49c995311236209c80b892d126225dca2a8d0319da195c32589730cbe25244bd86611f5e54ec827949315f24c8cc54901f2a7e2e4c5bf9a651eea6a4c86c8cb3181a3934a0b8e892a0a343c9a086bb1236209c80b89312fc64ebc37c892d31d24e4c4bb93c51936329465d8e8726da34acafd8fa728825824a5a8259161246fc9c69531072a2f8c8e18e83291663dc4b9815d104e1aec4a49a7f238a628c259963f278e450ac7bd6c31af66184c7b93fb1f624ff4c1696f0a7fb326c4bb892d1262209c6ce93fd31224654c57960f249635accbd5a7792ee5824a5a84b1096669dca2a9a7528823a0cb668249291d5b361ca82951e7e5baaa2ac97d2bb2630cc1e872d0eae515443691952d9963de0e198f6b2a36544c18504fa09e2524b108827129269c44a48827119a59344a486bb12e63a244139a1522ba631c1c294e70cae0604a728973237e68541c2915d1d120e5435d89490cae0604c76915d1d1225cc17093b4b1db540c9c698ed300a25dac76c97d31da525479c948b21855396d3a94e52b9a59ac48b99a512fa5dd4861564da41625dab10d1fb12dd69c69bf8976aeeb4ecca4554e5b4ea0e544a48f41007e642401894e5090611ac16b82e91f5a024caa5971d023a04647dd923704a25dd4d3858c7870a42840e381c32cd66694861504f9d1263a44b954e5a9ca4284174904eb42b25ec8aed15d1d126aac4b789731d1263a4a208949072a1aec413891b2b9a2334d0a980512ed68564be89770ea2482ca9995cb342a631cb108fb6a2bb3a24413894928ea0b148ae896eac433a0cc16cf83305a58828aece8912925704d0b960912ed540e05e95029d133a24413894912f223348ae964ca9b353644bc4e8992f23a244be980512ed5366cc294d89d1325bc4bc894924523a244bc894927fe25bcc768f391f4a00c4cd552298ea225da9ffc979129225bc466882727fe06049058976a7ff25e44a4896f31da3ce49ff875112ed4ffe41389490d76246c80b892d126225ccae6897929ce5b14c6397e31ffe4e4c4bb93ff115e41f44c5880520916576cae92d512ed610e1ca9502a35f6104a505ab1aeea6212a31d3d528c53c2e779924aa9cf539c4a48f0b0c96490ad55d4b525aa25da785c82723b225244b789771e1625ec1c29aab12f20e54d58818102f6482cb118973235e25bc4bc897b057e57528d7d25905366402d58daab12f23c2c4bd838521c633bc57c932326162dfcb80901f2656326c4b794931292209c4bb972d17266994c2e91e72662539c8ec86bb1b3a340c4b993b5356235ec9c8897d1ad2245c89488ab2a32696c76a8d2b2e162c24606911132fa589c652993521b2343c99e8d2328c257ec9a595ab1b06365498d90e7212649ec8d78d911afe35bcaa794a12fea2f8cc57539192f60e144b794952722093c93e865f2766430c0a981c3301e610c914539192f60e14a4a839512de522c8618e2f1e7248749c8846108c6095412d8fbb2a060324a8e53b3933a0944123839512f66424241846b1f765474b8e80d305a6552a9dac97b12de209c35d8949276a57041ca897b070a25bca4a980f2112430ca479909048e0944241846b05b24eca9dac97d122e5e947b190a12769603e4b7815303863ce4c079298a18742247be5aab92ee25244138f0b119a5724c02897d12de1d447448f391f4a00c4cd54fa592f601f4a954f0b92de2524413897729ce476435d891b202e25ccae68931125a3c2c4bc83951f4a06040bd92093556482c37986f92c46230c42c8857108e430c8ca990d2292519ac86cf1724b263cc14d98d7012264343f892b50bd2178c9c74fa592de524c9918b7f2e02407c4a4882712ee)) (q (ReplayFast.packedGroup 6 0x25f49aa96df3152407c99590150e5a22ac495881528466554b958ed5296a3d8cc1e9a1d172660148948d6912de524cd32985d23ce4444b1396b4b4673034caa8b7f2aa625bcd19897d1ad22054894892b11566014396972d307a508cd2d8b932a7662a476a9a4122226a4ccc7818124166874b5a598fb46625f440a972d2a7660146068b7f2aa662a4d20911135261cb4455892b28466554d2d8ed5307a21d48289063172644a46b4896f1f6a51044b99a7712fe663c1ca82a333de58fc1ea9a00b31f35ecb5acb7f2aa669048888cb312de3ed4a208be334ee25fc69589732926372c6ce8d0315f2699472694172d6a62bc5849863331d68ce4b78fb5288225ccd3b973ca09f69d48279a32ae7b25fcb9e97f0a09f071c8274e5581163954a03504fa16a45e2caac97331d23ed2d14ce2d1c56389405a9a28a3e745dcd4b91f2ad070fec79c4fb5b4ee25fc4b984f912f23ed432589770ea222cc466980532c261a44be8521105a41c2caec81523ad3ed64bc8fb512fa60144bb5a11b42262ba851c65721455d46ba8907a9f6b69dc4bf897309f23ed429081eb2dc53ed64bc897712e669dc868c8cd12fe25bc27c97f103d645248688143049257a4ae48fb49d13192c458894132c147ce8f99624aff332c44bc94172ff169ded3b896f12923a2437b882728ea1aec1ca864b129265727c4c08b06925682d3bda771d1225cc35d89491f12209cb41897d32aa05ec82782bf2ba9413e8278cb312921aec4b98e8934ee3e24413968312fa655460689772e5a63a490486f731b24444a49920b1186232ca3286f90de6474cbc48b9316fe2be46ce8d6b02f654ecd4990e31a063ddc9e29acb267a42f493e94412c466404bb281532a0e2c24cbe94171c56618469594611b920e141ca837929822f8c6bd98af2a025ad46775901870a00c4c8082bf205142f6a208395237e4e54d509503217a0afc8ab595592ee482cb11972d28ca0e54c74927d32125d940e19a75027e4e54caa95032b826582bb2c3851e82430c8ed9173292964061c283950062677414d9028ad0769dc1c28e89072a209c7c4897331d22be48719493209e32cc35d89491b3a340ca1b9503272a5a0c0bd9209271e2f8c37986f70df2303488d870d16fe2e4cc5498d92a7669948888e4d3526505c69599a332022c2414d89772ebe482c3ac962333ba5d941ca829b2e3a0d1476357659b925d94cde892d2a7a216442b93c5315e35ecaf78ed3194e6104677933d1f3a5284bec568392e6252435d8f8934ee3a24c748395286e540c9ca89172f4a428441392c7223669d47a0990900625a0c78d4f89a6464c2cd3b94931d1225cc35d89490cbe192c32b866103022dfcc548b9334ca407cc2e932b23ce25dc64d9331070a209c7c48faf318e69e44a486bb12e63a2457c93230cae192cc54901f29262e4c5bf9a6530ba326c4139a770cc2197c7c48faf318e33bc6e481811a56479c985932b2662438c8278cb31b3a340c8df82591386095412d8b09181a4444d4996f721b24cf47dd9a7721c6340c330894915f24c8c32b864b3152407ca498b9316fe6994c2e89771936197c7c48faf19de479c985932b2662413c4b98c0d22226a4c86c933d19665bdc12c8b091b92060469588271d1263a435d8d9d122e5e944558be31c9a54146878d232bf63e9ca8c825b04aa694479c97751e8154666b4951934b656ac76a9517315e46bcaa74fbb92fa35aca308fbb09fe59ac6bd95a717c639346529501197662bc9a8945104a2118c8a74fbb870a52541ca8fbb276609449c68f412a063ce4cf4846130e13eee1c29495072a522c9fd8f411e72118c2308fbb30e24294cf480c906f169e6d3a9a33211205746bd9a790cc2252432f8faf19de192c32b81811a56209cc548e8912e663a4d3b90e32926413c65986bb1a06245c89497a51e823dd4d04803f35265bdc7699459276a4cf468793911a4635a4be695acb4f325f4a4a948f2766430ad28c46308c20fec1fb9a509f13197c32586570cc20604d3b83851d120e54827897309f25d648508f892a6269e4330865f1f1254c44bb89731d1269dca32897d1156245c27c90a12eb2195c32597e30302209ca208385072a1aec4a491bf138609549c69ab1209e32cc64d949312e63a24d3b946512fa245c57c93230cae192cc54901f17262dfcd32985d12ee22aca8c98e9104e696c76a8c0d04b22c24cbe8ca51976479c88896f70cc2197c7c4953119de54148718d0326164cac9989a9321b24cf48948d6909f206046959441072a25246ce82bf1ec64ed41689a1b05b6331c7a096eb1d0e04bccf78be31af63fead58c37906f64cb405c84b10a2e12ccd5899092ac211acae15ab19e826ac4d03936f2c625b94831887527164aec9465a79b46669e47d0815d02ae00fcc849a1b29ba53c49da846b1f92145c19a906930e208447239274b5634a24d58812f26de5e9c7bc4ffbb15e3fea7c4c9731d1269dca32865712ee209c4be88ab34b6245ca8c8395030263a47c4864b0cae25dc57c93233152407ca498b9316fe6994c2e8c9b1a5625cc7449a7728ca35a48718d0323ce4c2c9959331209e30348889a9319665bdc4be891712921aec7268ca51f724cf4a308be3104e56044968f7311565464c749a5b1daa44a4bf1939309f20e546ce8259275e2c2437c98af278a) (q (ReplayFast.packedGroup 6 0x25ccbd2896f02fe3ed47db9394a76f33b486c933d28c24edc7268eb3161202d486653b79af644a46e48c9b12ee3294c9a8d0f1a4657ecbdd954f1a3e342c9db8cf6ac3758cc91589772c3625e47a691d2ac3769dcb1986bb24563e4c48b8817202e25dc39694b735a21ec4b0d85d72cae186c45599192bdd586e6068c9b16fe554c98596330d7648acd5b901f265640547c99a412222589cd3b8973122e52dcd68961b19da43643d8921b2f8637241ca847712de05fcd018817202e24c44968be3225234aca4989771af6340c9c98e5517266424be2933d23ee3934c9a8d0f1a4657ec7d3934b2012326c6068f932c661aec9159ab712de524cd3b817f296e6b443d8921b2f8639545c991f71c9a3294d01897308ee6424be29393122e586c6768817202e24c449689771a06347c68593b719ed4026aa790091b065a7cbc88fb7258e4d9465993950df24d8457c93c5249669745909261310e39d47615a5db15e2c2402380b534ba55e2866c2c3072a05fc12c80472f22697486653b7af224b1c65986f919764eda8fbcb7f34c93e4ed3b96330d7648ac4be8f9312f625bc0bf9a0323ee49f4a45807d2a5552564bd9495017a6b127c9c97d2c6648ac4bb8f931dbe3d348e9d7c32a663e6c48d86bb0ea2233441396391f6e24b48bf9a9f0de61be48ca91d320fa20148249a230afe3ebcbfe923f29724bba7a6da772e6625ca916c6bb1236209c80b892d272654cc7cd8fb722fe48b4d4f86f9307e465483e8805209246acd11857f0bbe3d347bd92ef26493b7eb1989771f2654cc48d9a7712fa1aec91589731dbe52dc90d83952f86413c05e85d72e22411c9bb95cd202e24b491596571f0a58cc2eb9047140269dc16183951f3625bc0bf9a0312e61aec3a888cd1f6e1134d4f917f24fa409cb6686f32916523c83e91d322f20d6cb5c88051f924ad42ed8794a09f69dc4be94b7243625dc8278f929cab4f948ee504fac661aec91593932f8669dc28c851d05860e5476f84772a663e6c48d896f02fe680c4b9911b258e1d4446688272c723edc8e1844d3212093c37c9a9f125a4e549169179232a474c83e88050fe24ad42ef87951f925ae4a47904f02ae5b327c9d633123669dc4b7897d02fe680c35d922b12e625e476f94b724360e541619ad12f861ec47db91c3089a3e4c93e965729163e14b668f7d011639547e591569f2769dc4bc94b7089a25ccb19891b0d76470cd6887b124365f0c7db88270a32147416183951dbe11dc4b7897d08ba05fcd0189772456446c9638f933212093c9ca96f122f23e14b668f7d1cae0d3c1ab8fa12ca641627c9d6330d7648ac9c99a7712e625f448d8979296e6b44b0d8ced0f62486cbe18dc90a3214741ca8477196625bc0bf9a031ad66adc6958b7f2aa6524c64d89771af63034681911b258e209cb1c8fb7238669045c99909049e1be44968931272a6a7c88897c522f24f148e996f734ca6b2c7c994591c9a4cf46878ca528c2348c65d95fb1d0e33dc6858d1f2a9e5eec6c5986121de3a04730978cac3725bc22e817f358a586ca04813b2502470c850549592f625bc0bf9a03070a4224a4a90c3291e659c383938ca45758cc4b9922b31d225e4abb8976a2ef45dcd4b91a90ada1e74a5e522bac6648ac4a4896d016a69dc1cc897301260964d4e9633122e25bc0bf86bb2f4a559ca6a81530386036406b92771cf24a22915da7712fa25cccf0c96d04b2024c05a9983353a25bc0bf9a0329aa3ffc1c380d901ae67849fd5327993625dc4bc8cb123ca4c9ab19d63312fe69dc4bb8973245641c44be96750c4622fc4bd9ab5070a6964b3b80bb01720dac8a0998d2ce601f49b79065253d61ae57c9316a0e325cc915897f34ee13e41e19070a45725fc28f9a76adff5bfcb9456ed92fe5004b9f5a21816a688282dd1d90b0a416ab19c97f34ee58cc4bd96ed12e558ceb19897d245669dc4b7817f12ee61ac4b9904d310252dc828897f280211448175051a3be431c1cc904912ee25e43cc897d1256233483b8739102a22ac828983d0c36595c9ef89410df21ff4af5586bb4ee147c4bf5ab7b56e62a2b19da7712fe25cc28f9632a0cb0c74b01522ba45669dc4b6897f0732147c83296f512f541964be9a7712da25dc40a88ab016a147c832839912de05fca0a90510e5a61ac7de844123bd48aed3b897f0a3e0f0cbc5896f312a11744b68399016a147c0bf94d523be632c224922b2ca64a0409b97f32bc9644ec899412a58f4b1ca94866122a93ed61ca996734ea61427f1cfe312d969de4b9897734ee25fc7da9a3331d2192c37b88b329f21484c73967527de25eaa7cd17f29f26582a3ec96d30c651f2d19da3312f625cc4b78fb534ee25fcc7494230cae0e54a32897d2faa5704b6f8976afab0e14a81837b0a42446aa11c977284625f4c028cb3225235a4c548c0d34ee25fcd19897b21c633bc4b984f916fe554c4b78fb51b9636746819a412eb64444d4990d9267a34ac1ca944128c25f548748d0f1a4657ecad5934d29f636546c18d7b05463a8c9c490e4afab62a45c9896f29262dfcd2a8e4d1d665f545845269a13649a28accb21163e4984301811d22b149a64be8b21163e4984bc4860324d1508e4b98fb534ee25fcd19897b28ca25bad19c977181a3ed4d3b897f3466148464d8b7f2aa64c2c509897331ce) (ReplayFast.packedGroup 6 0x5b3e9c4884d2d9e45a4c87539792f6638c28d851728820e1474184d1272e54d4b4199b8a72f57a4a338f7931b60de49cb838f274140eea02903ab0db66a44bc980512ed59d64b998e9335225e4c028976a82309648cd99a302f6055cb218f62aad71aecab5502dab8225dc3ac96f1205a16cca08970aafc3205445188c330d1634e8df98d29e1f436499f53a185ca5afeb5f9108a43766a440a921b12de192c9d088ad0dee188c78798c734565f84b3a852128ea25dc456864b32c2205437b94f930da1d9c4b687e50b6a668cbed5675afc266a440a921b12de631cb3a89471d5a25dab3ad08b119625dc756c81512de22b4d15864b0dee188c787897303d65e4c4958ead2cea3d2cd02986d28ba5b843f285b51ec221bc3698f47232a5f6c7a880bb287d5f86cd48815243625bc32588ad0dee631cd15897b2fc21484a3a99a312da53e44bb57e1a43625ec1c2942b12de1bdc05e97e112e64fbc4bd51f5909a47d4939521bb35225e4c028976b35366a4c63851f345566a6c6399a9243668aacd4c977335225b4c6389790e7a2334980967934554c064bc880720ed3cee9698f0f1e7566a6c639a2b3352578c4b98259016a4c041ec83db2282023497984512c2a631c4b980b504b266a44bb93012bc6676c8a0808d25e63ffcc779016ac2b25e41ce80472c2a579a80bc73d119a41da980d3010732477a980c977335225cc12c80b5318e0b0c4bc96790e7a4c049ba808d25e63ffc46690769fff431c403914501aa4852cd4d9a93456631acd4c977335225cc4b797332ce966a67f3897aac671f942da9a7d2fb549b66528feb19ed670ece1926ca22f2e4c4b98be3292662bc88b924b2d126824763530183e64c02911c2bf058a488a7a1cf4312fd6a161659a84a133431c84c59f584b667d2c63c977318e58cccd498c72c6625ccc74957712f1631eb19894912ee631c7ff901712f60e14cf09a77281625e446697bf0cbe680c05e965733b63c7c8785a03a02e25ecb1999e1102e22acc63988134e625bc7ff940b12f2233435d9a03122e48ac9c993af0df2676cbb986cf2cb14ebe4bc9a7702fe58cccf089732456057427f84710d764ebc82d91a32a1666bc82994d901164e0c14c99df218e41dc42e9ab32325502ea5b9a76b18f25dc91599e134ee58cc28f919310b221744288931125a10fc7ff901712f6680c4b7817f102e245c4b986bb2dca596439090630c36595c9409393318e25e43a891ab281656a483e4fffa02e25ecd3b896f02fe25cc91584ff12da3ffc12c80932a9a02d41cc81c333066a749768105068e546c89f8e792501405eb198949202d5dce429884d2f9641da80bd9e13592680cb198817122e48ac35d901710a25dcc9395a03b4ee25bc0bf8973245613fcb1986bb35a2680c4a494c52f6a3ffacf0d9e112f65f0cd3b963333520e14a6a896cb3c35f0cd3b97d712f225dcabb9632af8758cc4a4897d298a69dc4b9922b35a258cc35d97b534ee25f44b7817f340648ac4b984ff1ffd5ed64bd896f02fe680c1c297b4a98b53144bb5ad1877613fc14c841f341d5316d3b896f02fe680c22e922b077625cc0ae96330d76246ca629633123669dc4b7817f340648ac1dd897302ba13fc35d851f35a25f0c3d899e11f6e49f4a4591d305460e54ca89694a98b531441395c1202e2164d5b91c705960b344bc91d3273a5e14bf1943920ba3e0c9165ab792e648ac27f8ffea3a7474c4bc4fd18e6a1e5c7e8522ba45658cccd49ab6b2e75cecb2b5abb92f60e141e184d1357665cc0f999fb29464e5c13e831d254d6adeb1989491a562dfcaa9930b12de524c64d8977245635ecb1986bb181a69dc6819ab7203e4cac80a8f9322524edc4bd8cef21c60e14a6a8b09292a35a4a8189791962479499b90d9267a5184c138e3f348244449938d0f1a4657ecbdd954f29423fac65290d52ef9609e6bd8f93225252546b48d2b276e25ec8718d0319de303464d8b7f2aa64c2cb1986bb24566adc80f932b202a25dca81897923ca32c499b90d9267a51849a59a77070a5354584881712de524c4b98be3348244449938d0f1a4657ecad58d831b2a2be4c138e4d194a3faca50954f1ade35fc6c891b921ce424c93d8ff926ce22ac88d936522b22e4c768577da10a3932768ced126c1609e40b8eb3201e2e4c5908b1f24c2477446b867d304d540ed3b93b712f648ac1ca82c32a065df488d8b92aefb35ec7c99129292a35a469593b712f6438c6818cef181a326c5bf9553261658cc35d922b356e407c995901534ee6904888962721b24cf4a308be3243637241c294d5161225cc40b896f292625dc7598e4d194a64d46878d232bf65eecaa794a12efa22ac8ac8af9315d609ec1399d92cd95256d3b93b71f2658cc35d922b12e6525499d8978a76f3e4cb19922b12ee4edc4bc95332c361754bc8561bac6625dc9db89791f261cb440b961b354a1aec9158917202e24c44969393232a56a483e8fa8a76f58cc7c989772c3648acd3b94b724366b44be187b1276e175c45593baa76f58ccd3b94b735a21ec490d97c31f2625dc39688172c366a946b48c0d19362dfcaa9930b0d7648acd5b901f26564054d2091112c4e245c80b8931125a34ac4b7949312e6340c9c98e55232a2e4cad491e3276e58cc35d8f93122e48acd3b94b735a21ec490d97c31caa)))) (q (q (ReplayFast.packedGroup 6 0x1cf48d5879f0f2e25ec1c28cef1a56372cbf28d9d301e146cb538e251c4e38a4018948b306e506c123997d21de665ac07c96f12f61344bc3882d2b92603c7a981c70062522c942928107ca5332ae5c9790ea225ccae59a170a3e6aeaae5c97b12f21d44466897325f225bcbf295cb228e3e0ca3158ad92da25ec4b9999b335225f47a1897925f225bc7419462ad4f25bc4bd84d134aa0924aaa807d02865a9c105546392f60e14a319554a5f3233432595772fca4be2b7ad9a912fa0ef4c6389790e7a23343a88f4312f65bd492997e723561e643cd897309ee62b432f945b0a3e439435d97e3104e420cb629393115e60fa872d9a912fa25ec1de90e512e5516e92984d128b65e1c86097e3126665a6841939332d162b64bc875112e625f4c56896f077a1344a57851f342e4392a57c3bd2f0e52bc7979a16b15b2334325957725f25f944b956f5b35225f41de98c712f21cf446687511e8625ec268838512da02d4b7a9895315a25cc74184f73336672ccb8920b20da4304ce2851b30ae40643cf90991c795bd64bc875112f625bc459908707325bd2ccbd26d332d65c6cb882590302195c8769a19007665ba80cc96d333625f474198ad077a1344d0c996f2032547cc2b91b520da38f47548247285d68664be813f34321084cda8f789e873d0ca77897b335225f4c3698e29e8725dc7a194931292372c50994ef335225f44bd84d1070a33bc6958d6b318e25e465888cd0e7a1d448f28c9b12e63a0c8679787181a36741de99a7079635ec88f88b324ce50245bf83772aa6431c82193ad23b25c0480f975b2a7e4cdc88890d9264e46348798b9334ca39346528feb332a362c8709a5307c6071ccdc8e3525013d0ea7799a912fa25ecc3698e312ee25bc4598949142653bccd4897d12f625e4cd38f4312e561b64a494ef017202ecc5a8972b353631ccd4986d2b0668ecc0b8977125620544558f4b0e5a1d64b7097ed1dda186c32f9ac1216255b2c0bd58330da5704a7794b4a34f469cc0b57edafda40b44b65a3bb47625dcce180b516122be4991921b292666a440a93bb1ca62e4c5cd9817203e5044c639a2b12f60e14677958330da57044b98c0d22523674c029675196634ac5bf953b34ca61748f391113526436464d96791ad2696c5f18e4d276243a465297f519ee50143ab87592dc2205448b956f2ad61edc30d865f3582510cab654059b96665c6bd94051ad234ac4bd8c0d2646524c5c98b9b302e407cd32985d23ce44446778e4d21d2326c65297f519ee3444cc995fb2b564d0c9a396f7070a545caa790e3313652d48ac963f2bea445ca588517084a109caeb93aaacf3631cd15921b12e625eca3295829ca7233c32b889cb29b192c8bf59c3b0da25ecac195c1070a0e541bc53b192f62be4c578b21163e498476a807d0c064ec431099c2ad4f09fc89756758dee192ca7c5411b18e68ac4bd958312e6486ca08896ca777560cc3695c129de52d2ac1d9a912f260144bb586db18e66a4c369583102a4eecb3a80b512da5fac7db9a3b112d59d6cd4921b12e64eecb3a986d12ee2054c6388ab300a619cb5388970cc265344b68259073a011ca838e5302ae488a9ddc9772776631ccd49a2b29de59e44a38941142659d4c3697932fc225ccb1980b5017a639c9ae5633b352619c4a38941142653bcc6397e1243658ccaa89a7d0e5a22acac1892b102a507c95993b11d8621147bf95690c361e848c096570d8e1b3436592330e0a3db47cb555192da3aac12c955134c14eeec6399a9345653bcb3c89471282284c90d9675288261b4bc997e112e65044c7180b9017a62d44bb935d92da5facac1892b102a22ac39696e526ba4eec43794211cfa40e42de94b9258a48dc36b90c8aceb66a44bc980512ed61b690d986d288266a4c63967524a668ac4bd8cef2fc225cc6068af926464c2c40a9129292636746959411161225dc64d88ab300a619c65988cf17262e6cc0b901f265640549cb8c9b318e66a4d15921b12e6303457c93232616524c4678b931736605c80f932b202a588c4bb9805196622ac4bd9411161234aca20925319de20548948d9d29de25044a498e3017262d4934931730ba479c8888e4d21d2329465d903b12f6638c05c817b312d40eec8494b519de326c888962721b225ec05c98b51ad2372c15f9467273a40ec6bd99951d0e092426b807d026a5a24c155397aeee5a9c44b8b7f03021984d32956b30ba372c8f391112c4e43649cb9a071ad25074939997d1af643a46529997197633dcbb68be3315d4e5e67798c7335268ac90d8973181a2be4991930b2926233c5c98b9b302e407c995901516fe6994c2e91e72222589c86c8dcb34360604b119805196622ac4bd9411161234aca209253070a20548948d9d31c6145c28d93971ad25074cbe8ca519765afc5c99493181a65f46528cbb1ad233bc991930b1736605c80f932b202a6994c2e91e72222589c86c96f71b96588ca20897b070a0afc9ce953528b23a1c67b99971af647d49b79554ad7f43a41bc838f24e635ecccb8cf72d7e3a1ad03c0b9288225ec1c28e8309a257a4a04946731b609f4d038e5d25a24e0c78156bf998e5a2416a96bea4e722ac40a884d24e64dbc39094bf1f6e4e747c196cf1ef15076455881516422c7c93092690c06249ca0e5535998e575cb4482d12d7d) (ReplayFast.packedGroup 6 0x4c76871933eb09f613c98e90929f1f36448dc4eaba1c63c3a914d34b24514b4ea3095fb25a546c6857934f34c6424c84f912923cd6af65e69abcb283342cb2795fb30464b4eb9795ab2c5a479c9695309a612650465391b0a6474c8c7558f8eae4f5c9ccf38eb4a643365c990531b9b2e4c6a8dccd97237163766ca9320ac5b3654b1651e79b2a4c6a9a0cd711afd4da66b79368afa3329cbe8584f9b3a613ad31cd9d34c54d4e6ce9352a63b367498e4ed39da64d02bced79d2681436686c9340a67b3b4c99e533faf3a4cfa98ad31523cd6176c2e91e6b14f629cc6e5675b14e33e296fd1bf036a4b7abefd7df31396af6d5e9674a46b48d44bf576183d65d82c32dabd30c969ce40a9a72b17f62fc4bf5649ac9225b2928d25112fd68fed1f97bc9ebf3bac7af5abda34e6af2c58d1a717264c5cd5e98b112e1578699795e0a9d7444496695e0b16362c4a759512a4f349e4bb457dfafbe4c42cb5d96b2d45469e8d38f8eb35366a44bf54e38b065122b09cd0321c6511a877c96d21de584c12b94e324296196c32949321a15f4e40e97d2b4e722acd3959c182a66702cd1c97f1266205c48a87ad21b55f7ebef924ab0f73934a4d58158ea26052befd6892f615a8e5f596a2af531d44b625181902a394ace9d9d32301684e3308759112d4d8e9b19a12b1c3438cbfd59c1827a67028d0cbcd13124684c7097a8a9332df44b78c9b12ee465c9259399293250ca9e4ce2512e638b49e489c32fbd46de45991b6b3eb11d4cfa5807b00e10c4215987aa4a31b143db9250a0372f344b98be321fa406a843cf4b1f6e658280dd01b2e514ade2bc92b6a46b423c91a554982f65522c8ac1d532293f664bc847f008a0b147ec5933a28664cc7be50d1979a2df4a898f2725455b46ab29930b11b342cd049848a9c7362c6c6919130c210c408794e2a41b5d040f59164a5bf476496f51ffa3fe20b44f6972cb44f25f40a19a26b3e70d4ccf95103a2064832b9ec7090e06478a725ce4b1f95576e5e6924b2d126824a58974f2bb55416a2c95052d126824ba792a2a9c704444c455dbabb64c427eed1d9200547ce4b8912723e63f72d0fcbcd29225f04d4c9a1e9c97476c27c9172aec3135c27b9760af9f3654be7567592e659d472594e32a2559d675e8972b35325248b24f8fa6463e3abf5d4db2a7d5b8ea33839506f13d0e6ca8d6f1afe5f3ead597cea8eb33b49935a9ba9d2424acf8c1c7038607240e299f0a4535cbc6ce9228ae03431ca9057abaf56695a7eacfd51efd3aae7559700b0d75c3cc35531b9b3a4c6a8e6cd95237162fe26898bea037614c80d9a3ea2bf25bc8af88bb239954be4b680b52a5d3aaea759a56a5a7427c84950579a163bccc2451a7a51e53ac8d35229b4c63654914901ca47b0b2ca00923ca2bf25bc8af861d20ae4b4a914d31b213d5e4ecac8372a20b53a480e534da69e56ac84e8d7ab18f35bcc6355e1996225e499b95e12c4d49b64bb8c9b24d95e7e5cd979ea6cf4d9c6c955abab564d32c63d5ab1b09593e6888d24a683343c9a0532b9a1e3492985d30b26554006800932aa6534ca499553539b924d4a990cdc9264153a66e494e8b4c7372c9a9562d9b964c8284fcdcb29d141be837909f2c59402e4da900ab07720b4c1d4e559caa25d2cfac4fd33e95bb64f196ecb447688c4bc547da8fa25caacbd59712f541b622e906caaab55544bd545fa8be25c27afcee71ebd6a26d449a62a11338bc84454699dde51a2bf2d7e512fd6a3627e9a8cb58f07bcd635513a62a544a7ccc45f1f315eb60f797acaa930f04aa454efa9de593a98ad70126295bd6b7a897f318e252435d91650f6e209c8828fb7126658e4bc986d122fd5e4e4b996f512fe252435d98c712da02d412c9793104e4594882897b0f6e0e147db92291d560e74ce4970b349a6a6ca3a81571e862252914d6f5318e25fc41386bb129244148b287b72f2625ec1c2896d12f248a4a6a94f49e87541c4b756f592ee5bd47a189732dc6148428f97eb318e5e4ccd4897d2cea25bca20973cafcf09240a1807730555b8eb7a98c72f2625cccd4897d09f207acb7151b7919a46dab3ac8b32ce95faec6397eb12f25f9c46689771e966232af5c9410df222bcaf54f4392ee25ccc748f42b05707ac269982a9e87631ccd4897d12e65bd47a185210a3e25e43a896d12f2643427a1c96d335225f44b996f5318e5e4c05a8f4312da66a44be8973210e5bd4c63979333466b3488f99ab005e4c7cc605acd92e625e4466875130d207acd6659a392e625e4466864b116646dc0f59acca10f66a44be896f12f222cc3a89087318e5bd4bc9896d12e602d47a1897312de192c4bc88b30ea2421c46691b703d66b327a1d6ed2efd5bd64bb99a92dea25f44bd8f43334647ec4b7946512e547ee37b864b116625cc8fd97e529f1668eb7a8f4312f666a44be896d016a4784cd1993912e643fcb68896eadeb3d0c677897b335235ac4be98c712f232c43a891e5119a1cf4b7a8d7b315a494cbf3990521e646ac4b991d917262be43cf87990f364be4991896f16fe62a4a498e8334ca407c64d8c0d30ba6b2c8f39111264e572c7a1896f335225f48ec897b09a20e142f585e504b2615c840921d27f1572e58495cb0302197cc0786bb2fc624cc4139968b01f43cc4b7949317262dfc606989512f2)) (q (ReplayFast.packedGroup 6 0x25dc1e7851f03d64f744bd973312fa1cb4a4e8299229213dc85588ab242650e4a348975059a65249ba96692ce625bc7c29ac720c640fcd22907529ae5564b2b88f92dad3c4640a98c31e22418c9e792669fef25e40f584f7079e147c9ee897b21565ccc4be914928724dbc0ae8977293a0a7cbd188ab0ea23fdc40a937528123c441b9567382ba11c427b83cf083259cc14f9640a42725f440a9262a93b25f427b83cf341e21d44be8815122a22ac931546990461ce4a345a4592da02d481996489dc3423c4bf593783ce64da8bec6c322f94926116807724913b967728ee13489408ea999234ada74a0cb6990229f8346fc3838fc0ad23050cb8c59238a3e4524c9154c9830a02eca6456a188be5a82a63c0bb298d4eae0e3824908b244fc9d5969129394546124817f22a2484ace7c97b070a673a715ce251c5638b472c52cf92fa11740a192cf28e1469e4b68b0b29a6469a964cb9125914cf64bb897923ca32c464d8d032dee4cf476990e328e95096a1294031f62537a8cbcf7928ce63ea924d1f903fe45a4ba09248b0f759c474e93f6a553610c4bc524d9d3a55527a7ce5f2aa93d567aa8f4f24993fde7fb92a8b19f25ec26b92a4ae3f25f440b971eaa5b3a548195a1fadea2f3458497272852687a72fd2a5292e397ca96534db26a4d34a2c570796125c1a9a6d34d319d52068b4983ca84b5094a015557929254cca7a4f23899213bc261929d22cd68f6ae09a3caf275e4c79155ddab826ae4aee50d3a1a625babf3d99f2f6d61ce1e79872a3a36a0c7bc59e392fe678cceb50dfa06600f4bee4f6f92e643f45f18bcd33ce4d247388f6ea9d754fca75531fa1c65f3ab90c4e32e4156fece899dd2b7d3dbe9478f6ea69f42bc9a79353263e4072788c389070a3c444bd4f3592f609f49c05a1fb5324a8ad1ec97712fa245445f8f10af130b2c9d24f1192fa25dc3968f10a1f7627c87d537b92924deaa63c2cd0312531a7b8c97512923dc2b30d7d71721627e018989e9f1f3ec44b782491f1e598284dd09b2f125c3cd1e887f1da9537e4b7845d29bd646e4be84e332355d7eba4975ea7a7134c9e959799a06435ccbc9a1f1e6938e6ba4948b12e1391e7238e389d4f25ec1c29554adeb5bd44ba4ed79d823b5c7535a0b8786637aa44d72f291139364b78b7d2aa66a044b8921917223034d328e4ca7f725bc01881e327f55f7e9258efb2fbd447605a91b512fa44742689a0aacf759ec86f5a0bb452682a849c249028601f48da982ab14f4614c5355d3a1d2574ca2c58a79936629a7c7c9c925055226b1694891f1e424ac46d613311966b64ba87070cae66b4bf785d523a15f3ec9497ceaff73c3cbfd94612bf64d2cb979a6323ce424e84f901da03a666484959eb92ea5bd45c8896d29a62c2c606997d33d65f9cab2588da936340cc46531b8cae5f2271cce3905f53cce64d979c9fbb25c44678f811fba5322bcdc143250558964b891272c4a5e6aa71c97111a6538c799531fa9d2479c98f931aa07f40fc4bb5479a3b21614a3c896caea35d44b5990d6b17725b44bc858511ae62ecb9d9556aea3435ccbc8d171a325f049b087f32ea16846584896d17c625ccc249a1129013a9e75389889fab39fc94154b9a9723f52c46d1b91dea6232995cd03288e4caca4897c11a165594c3d509da8b24272c46cd0319da25eca23932b311a46a2981c96d1616534c98151b999da64d4a4d905799da25eca23932b20ae449a9a0ceb320614ee64be845d02864ee4a38509da63a6124c70909ca00f25f45c890072aca09fcbc15a3f83b24a02c7ac2fd31e960d668190e33069593eafd9037aff640dcb275707a62e5c1aa88cb0916fa3acca889707961225b4c299707347d5e0690b93e32f014da6b789a72ad6333b4b5851ed972225c45bf91ed12dd631ec63936926814c86ce08f7cadff5a2477d934d2dfd4d069a0934f264246e484953679af63d0a98fd31f29113d0e857897d1ad244a47a151b9a9d246e46c8931f26cd47b686b99791a2e3464a4893610ff247b48cb54a7a94e4732b58d4472656687cb58531fa25235aa800cfb320016b36a6d9000b0674c8ca6d55cfae4e536a8fed0e929364364c248d0b2c9e47f4ae7528ba57e4a2a818d92f1d7b3af4818520f981a483c818d03130654d36b449a092e9d5b2ea9196caa3131374b2951619156458444e51b1abf646c2aebc9732bae4624b449a0927563b1ac27d4892bf642bca30984eaed335a47879768a3a320a48e857cfa88e42728d8cfa7236148a66bd9228aed35184bb4509da8c257ec96b53699af64da484e97cea21f443c4b85a9b92fa35a489495ab318e6a6a8d8d1b1269a25f2ae7d0d71f4e42bc9a79353212653a48f395cf26355e769999480a69b35ac9a6587bb0f6612299fd33f2d665e72bb4d4472bf648a2882c97d1ad244a48824fe592fa35a489492d7ae5e56acd4d4fe392da024c7f192d71fc9612e726984aa69b631c9a69a632ed2424ad4dd35323ce6a6a868d32b2bf6435cc63934d26a6424ca7491e726363634ca39488aa27631c9a69353203a544ca745105ab56631c9a991e722094b769c492dcad47631c9a69a63203a5da684f9513a3ce4c6c84e8d7b291148a64be8d69225248a275ac8d32d494b4eafd93632e5e5224c27cd91269e4c6cc274eab9ed2612475598e125a5) (q (ReplayFast.packedGroup 6 0x3df403b982b12e54ea69d48972a8df342cd4c91eca7534ea44bc89772fc625d4a37952f221a25f4ac98fdb349225c2ac9d7e312ee25d44b79593349225c2ac9c9772fc622cc4ba864b275244344be84d303d647a4a37896d016a25e41ce8949008e564ca9695c132c1564e4bb88b312ea209cac9510dafc651bc4b680b512f20e74a9793a903d625dc4ba8949103a22acd09910d12ee22ac40e946f12da02d44bc839d2a5e4ea40f5897512920924c5e897b2872245439696d933165f8c40e8975129225dc4559a1330b651f2cc5c97133164cb41bc90f7040144364b7864b204a443495f932d06f2423c1c2897b28722454cea99752fc625d4d248976b2eb25c4cba80471d2a39baa37d3a912f225dc4ba97e3349225c4a37896f211a3f6c4be97e3275251bc4b7824903d625dc4558827211a62f44bd89150e5a5b64a86943912ea2524d099a4912e225e478095d910ea57043ab99c12ca263247be91db072a5eca7edd441049207ac2698fdb27a63a0caf49196b17b09240f5897729524084c5e99cea11b326c6598c0d27522f34bf1897712ea4234d248b931f6651bcc54953f22225bdc80090152c4e25c44b7949316fe35ec0f58979129234ac7138e29341251448cd97e328de25bc0188e29275209244bb8975349225c40f589792f96145c28d954b2f96146c28b84a512f25f8c4bb8975349225c401f93a928de25bc124882703d6252448a88ab0e5a5584b6c97492242482ca1b9a891e2d552e4be9a372e2e1184d4499112a95466e4bd8cef295255f48cd945912fa35a458491291d6640c4a4d931d30925184c7092d324962be498357cba87251bcbf1897712ea692441393a912f22524be5896f12e2071c01f824903d668dc9e9948b2e2e624ca3d911f2e92083c109928aaf974d54aec546fafc625dc4ba882712f22524ce3935528dd42369d481eb12f225dc4ba908d12f60e1426b807d2f964ea4bf1908d12f6135c1c2807d249a07ac4bc897712ea252412498b91ca240844be803120c65a04a68945f2636442aa2fc971007e517abe5c96f2f9665dc1279063339a56bca4b80bb0172402cbb094d106de0db498d906b007e25c2a2fd90928be5d248df9aa1225942364bc908d12e211fcc109933007e5f2c4b7990928be5d248df9684b2676084846897102ba25e423f84f7275207ac4ba9933304225dcbf18975129220744559a132ab66674124875712de423cca6555ba11a25c4aad89770e5a245440e897908fe13dc9d481eb094a12c4716903caab7556cb5e896eb26725f41de84d323d238b4c99824931a625bc3259684af9725dcbf189751292192c459910d22fe23e4d09908eb04325e4846897108fe13dc9d481eb12ee093cc1084a509625f2cc10851b0a2e093c9d4908d12e225e44bb97e3007e5b9c4bc908d12e200fc12789772fc625d44a4881d122a22ac39692f72fc625dcce39820a5ef25bcab0974925ed5b9e4be96e712f211fc0f5944127a24f4cb8b93dd28ce6a24b0356e7b38e25babe5ce2d12fa207448a872d207b630c83191bd2a1a44bca2b829727e538b60ae847f1fb647a47169932b043093c846897112f225dcbf189751292556c4b7864b1166608401f903d103a4bda81ec1eb12fa134c81e5821a11a093caad896f12e205744bc847f09ee4ea40f589752d7a25f41de84d323d24154c9956bdafc625d44bc93552e95556e4bc897108fe13dc9d481eb12ee5104aad897d103a2454455872d2db25434b5e89752fc6252440e8977115625c423f9909007e5d2497b56bda8ae67047be82972d7a129cc109388a11b25dcbf19a4912e95a16bf189751292493cb42908ca75325dcbf189752dea69244b854d192fa25d436186c511f223acbf189491156684ca68531b817a02d44b6931b12e948c6b78999c9db3558c76c4f4f92f601f47a75a3792de00c4cd553dda7a64f447bc57e3afc625ca926d24d25495cce4bb88bf2e65481e4b7818327715cce2b69094afc725d4bf19733102e481c9ee896f346e25b491889710c821c1c9d4908d0dfa07acbe5851f296d5f2e4bc88d70b0a5f2c97086670cca13e4b738f28a4634f744b7920712ea48c44bb5a37816a4f744b79a372e66205cd1e5231afae55dc4bc5979a1ae47bccbc57cb92da3e6cbe59230a7bb25d49ee89772e660b0c4bc929d25e64f3486a8970a7bb4f744bb52f3a5e625dc9eed3dd12da5ccc9039ac9122a50e440b89752fc6147c27c94b712f256dc8ef90c71fee23c4476988111565e440f596e734464bf4bf39a6e9fef147ca5b95b712f25ccc9038915287225d44a496510cc25efa979d14926e94f769ee92f327ba0b0c4bc94012e66481cd64929d122a50e47fb88170a3e060cbaa97ad287a5bcccab92ff06b65634466959f2b4642e2979d37500e24bcabd6c2c312f25ccc7fb88172f5a3e840ab8fe912e14f7605a9170a53b481c94e8976b46f147c99a9a36a94b02e4a525a37a29268da99ace1b1c3a4cd2903c97b0a3e45249039a3707b20f6c99ac2cd26695e2632091dc9cbf558c72f5733ae6625f29dcc96f04924ee27fbcff70a3e0b0ca5a552daa5a43727fbc97712f23fdc4b889752e6643544be5a3d92f650e428f96f322e25ccc1c49a3c9fef25e47fb978912ee1d448a497a303d613dc1e7851f27ba25ec855973312fa50e44bb88ab1e22) (ReplayFast.packedGroup 6 0x50548a090d326e9672ebf1896f29262dfc4bb8d2b2dea25d458499cb05960b349f48ee50a3e0e1470f9605294a5574a04832d06ed3b9677293e930e635ec6068bcd2aa64d24947953f22220b0c67693270a3e682c4be91291ad20b34ae08c9b26524054b1391e532462f84228910d200a4364a309ab9269669cc84296b09dcb3b949ba945312e55036114940cad430e1cb5059cbb396648c4b959cbafc625bc0bf89770a3e386470d80bb29c200bcce5897d12f61cb41b896d506e60e5c1c3897312de05fc12481eb215a4fd47919169105a594c973911f310964b69678f7cac0b147c26b93352c095f8e4ba851f2fc6477c16582cd325a57744be57e3afc60b34c918972afc725dc28f96f52fc644341e1897d117e44a46b483d907b650244168399161225b486399f91af652dc6958c0d12ea0dcca51937712f633b4b0e872d2e66425457c91271f6252244bd872d12da161446b870720ee1cd47bf979327da25caa44cb932912340c39e832f207263c47e891412f463dfc94d85bd23b248dc83b85f90bf63c9446a88c933a552268f28cb119362f34cf393492652405499b992928c24d2ca9f9111264e511cafd948921ae342c4668f0730924984a4d931730c95f8e27c89729dcb02e4c7858cf92f60e1403e98ce9db7147cd1056b199da25ec64d8cb1179a40c4b58949b2bf66124a448d0b32f1434e886813509e6594c8694e1f9c3e135c28f81ef2c09397e72f92d09fb75bd47ed4edd9dba3b6c7725513aa265f8cb51523db56a48f275ac9710cae3ad2af5c7fd2bd53936b7a8e4ca9d353a4b1698dcb4c753a4d319352af275e4c4bd5499a93241ea84ed09d2fc63aaac39c51f2fc661ca8afd15f12ed538eb7a94e312fd5f4e82597d312fd38e63258e38a2a345444b7501badea406abb8d77130f625fa8bec97522fa25fab90c4d72e41544ea899104a8d751ac4be5865b0ca6af2a76d4ed12ed5e9627c97a512fd41861e1906112fd44ee89d95ecad431454b5054c9859a5322c8ec977323a25faacbd59712ed5f6ebed8976b45f13ccbf19a2eb2ff65fc4bf57e9afd225da813d02712fd5066a0c8976a7df5f8c9f7539b879a5f8c9cd4fd79fae25da7afcf5f12ed648ebf199229def25e4403873d1dee15e42b68f1320ee4adc46494b8b23f54fc966991e9e273c4c4009114a3f347e4c5598eab57b2e444b893173579564eb97901da696698c8f394e9a9d24072c05cb9312e25bd4c05509f972625c4b7a8bcd1f6553a6a7497e3213d682ebf19a0aafff25fc36297fea6ff4dfc4bf50bba17625fad25da4b12fd5c7eb8f897eaaaf555c4bf5489afc65222811d02312fd5c86b90897eaff75f8cbfd4f719ee225fa9bdd37b12fd5d7ebaf897ea4535f8c91452ddafc64b728d8d7e3236158b6bf1962cb4c75f8cd315941afc66502bb4d7e32ed16926d24897eaf535ea44bf58bfafc662fab76d7e32dd95d2eba5897eb16b5f8cc5a4ecfafc63b3abf2d7e32fc95fc6bf197f0a6e34dc44bf52d5a5aa25face3d9c712fd61bebf1986ea9eb53d44bf5a0db41a25faca9d95312fd64b6bf1992cb5476a8c4bf5ab5afc66ad2a46d7e3291969eebf19a7aab4b56944bf5779aef225fabb7d76f12fd690ebf19a429e033c044bf5619afc658629fbd3f712fd3d967b2897ea16f42dc4bf50c5a18a25facfcd7e333f16116bf19844b3ef67dc4bf59fdb3fa25fa7cdcf9b12fd637ebf198deb34366844bf4fcf9f9e25faaecd5d912fd5daebb5897ea33b46744bf5981b30225fac87d7e3321d497e92f897eab635f8cad85757aeae25faa99d53312fd429ebf190a6b1835f8cc6055b5afc656d2c09d7e33025473ebf191ceaf935f244bf5577aaee25fabb8d77112fd5e2ebf1978aa1675f8c85950bfafc642fab9fd7e32e7d5e1ebf19786a1ab43544bf5671ace225fab35d66b12fd5816bf19604aabb5f8caae5531aa6225faa84d50912fd42b6bf190aca89351244bf5477a8ee25fa9fad7e327e94e7ebf1939ea21b5f8c85f52e5afc64b928b3d7e322cd41ce839897ea17342e44bf582b926625fa96dd7e325b53ce6496897eb42f1ed44bf56c5921a25fa9d4c7b312fd550e488897eb27b24c44bf59ed8d8a25fa921c7b112fd443e40b897eb26f20744bf526b928a25fa724ca1712fd4906bf19240a0bf5f8c82f4e3b8d8625faa29c3db2799682ed05897ea6730e8c049933904b2011ca29573592fe1b143d994fea6ff4dfc4bb957725aa52dc4bc4eb1ae4e4a3c5c98b7d1d6219b4b9a537f904e25249bf8e3b12ed4dfe4bc937f12ed38ee4138949204a4b54a5a50bb92e6252441389330f5a483473991e8a1bf38a4713896d016a437ad25c9773492692c8a48972b497050c1ca82492da619044bb9a49072a692c0a1824908ba42ec0188e3b072a060c9f1829b1e921114cee4e3b834a38ec0f08e4903c639140ee94c92b6649acb11847305363de4c9b97412f0a25cc7d0910f2a5d64dea5b8641072a6664c9b99990c821aec37b924333da5f72c9bce99326e02f405a993cb26f4d644c4897309b608bcc9b56d388ba00c4b69954305364f8ac27c97b19da4cfc81b9645309d51fec6b947e9c73195c71c57e392ee5f8c9d4875112ea2524b629815349255dcd0b911f12fa25c44b797491e725bd49e984d30492050cd1b99ab005e57a4c5994831d3e))))) (q (q (q (ReplayFast.packedGroup 6 0xe144b8847f12ea02f44bd84d700fa4f544b7864b308a4934ccc9555049e48bc4b991bf321e13dc0ae954107aa393aaaac9712dea55544bd807d09ae4a94926847f27aa558c1008ed907fe00fc7338fef1d1a61ba7f7cfef051a4d5c7f68e651c824a62733ce671c663fb48d6915aa13b4f544b78cef12f6526c999909d2d126824b7f912f17c145ee8bd9768a5f713b497d4ee3a23e22ac77153d592ee4f543a8897912f66a1c920851b0a2e394c753936f2bc652a47f388ab102a673c4b9902192e200fc0e380312dea135c03e902103d6418cc2f926f351221d4942991108d6512c0cb9108b39f394c4b89a872dea0924ce78972a7ab6a1c72989712dea09244bb8fe712ea4f54c02986712f242fcce78972a17f588cc848972a7ab3f9c920999912ee22acba49960a4836a1c4bd8e5312e25bd475384d7070a01f4952957d24824f547458e8d217e0c7c8ef53d5a7aa60ba729c9751ca6195c4bb8fe7300a5b7c9aa89789ca766647f3897512ee22ac8c054a99fce6a1c4bd897712ea60144bc881511563cf4a5489710cae394cb6f999926a952a6b7a9441305e52a27f3cfe712e54cce677897b2f3a4cccc70931d2bf64fa27f3c9751fce5bd44b886571eb666644bb8ee92bee6a1c4bd897d12ee3d6c4ba8fe72dea25c4c5d8657333213448f080b53336693409b88cf30b209fc84955f792da446c2ea9102b1773ba4c5d9a8712fa25dc7ad897b12ea3f9cb7a897123fe66644bc8751279657dc4b689771eb63f9cb7a897112f241bc5bf8b9115f260cc4699a8712f625d432b897d333241b43a893cb23ca32c4d0991ff1a5635ac6068cef29a602d488e9a29236a35ecc30882b335a2c2ccc49315266e444464d96f7213a526caf199eaabef5bd44b889790cae1c1c88d85d52bee3cc47bd996521653ba6d099a8712fa25dc7ad897b12ea3f9cb7a897123fe195c6958b91333235ac6068cef1dd23bacbf7896d1616534c05a95cf200e3f9cb7a8f5b333225c47749a8712f625d432b8eeb2fde25b4ccd80b512ee1d644be84d1349a04dc467985904fe424a803c9791962479483788d320da2dfc88e8af9345246d46bd9989262a618499b911117c6401ca0b909d1936526ad09da8712ee3d6c4bd89751fce5bd44b891ff34266a1c4bd89751eb666647f396f512e2195c12798bb12fa25dc8ff84d1070a5d040fa81f3273a3c549a2924f04fa25b48df929723c269344bc90a327965aacb25955eb42742cc4be58bba7aa25ea7f3da8712f625f4abe93d31e6a4f547bc4f5b9eb625e4d43897b12fa0e14a1580b9017662d44b94f5bb50e25ec4be84d112ea0e144bb89732dde5e1cb7a83cb079a3d6ca048377218e3f9c75ac9710ea225b475a8707302262ead43da87209625d2d43c97b00fa0924d438975342625f40a19a0d070a3cd49c0827f12e65d4c8ab96f52b7625c4897865733ca02f405a97c912d9684e4bb88ab12ea64dcd09897b00fa0e147e7951d2ce24a94b1a936f12e644d48b08ee1248e59ac718896d24aa192c7b2525592ee22acc9b897b00fa3f3ca8e83852c6a4dbc8b0897534263b84b388973248e4a94b358e3112da4954b7a976f2a8a25c292acbcd1612679c9319255328e43f45f18d2b181a2dfc9479a412eb64444a1492a32c52326c6b48d031a2e33bcc9a91292f9d3d96335917ea2c325d4c9b897b070a01f47e7967112e643f44bb88ab2a3a58d49b792632db22f8c6b48d171a563034d43824919de3bc47778f8722c23d9474d9157343a25c484f98a916fe5bd47389553179a5c4c8a991112eb650a4c1194b12546326cb148f45326a4274be7949b1a064dc46594fcf92f625dc4ba8d2b070a22acc9b9a13181a6a1c124807d19de326c7e795c123c21d443ab896d161232cc770897317c643f472a89771f9e25d4455993734261d5c3a895c134565d147db92bf06420c9ccee5a2b92ee3f3c4bd8975345622acc9b9a130eae3b84923897322d2599c09e90529cab340c871834925523954776954512e22e4c84f96f52e4e39c45e693db323e50a48888d6932524a8ca3099352936584cafd9a9b306a61246649a0929621d8ccdf99c12cce21d48b496e49cab25d405e8979072a25ec871897321fa2f8c4bb88ab326e684c7708d2b070a303403e8cef1ef63edc8b08e551f0a4afc4b88b93213e5024b7a97271ce23cd414d8bcd323e50a48888d6933ba4a8ccdf9823326a599cbe798cf33215d164ba8ee11dda5d127e7c975326e25dc7e788ab12e6686cc0a89789f9f25ec1c2897312ee3f3c4b896f52eae588c4ba99372eee5d7c455824912f601f4cdf90532cce65b48a799c109c23ae476259bf92f604f48299671337e58d2954d5c10ea24aa2b8dc2792c696a1e9ea897ab3cb6794d43971ab19f21646bd50a7a2d2599a920c97b09ae490485398cf063e548474891deaa4325ec853831f281254829f4d3472b25458e049839922c5578e4bd807d09ae0e1492657e3981a4a8aabfc1eb2afd59eeb3d9714a93f5bd4d1b896f02865c6467698d71ef2455c8a795492e2a52c4be28d7b30c26124a4f92d6b437225cd0d9868a7cf42244b95731aac65cc49f34edb845a07fa990c87526413ff612481c71ff9672ece58edb2fc6672caf193e912f5578ece5851f016a5dfa9f4d3e90a3e02d4c65896f2bc65a840bf98132d6e) (ReplayFast.packedGroup 6 0x5f964bb96f512e25f944bc98b5333225d43a893cb227625cac5ac9752fca25e44bb980512fa5bd4d108eb52e0225cc05c80bb31695f964b997e50a3e4cd44ba96f512e225dc4bc88d734b2147c1c296f2b4b325b42c2870709f26ad4d2c9677218e0dac05c9077247245047e499852f0e0c34b0157e5afca25f428f838512ea5bd44b880bd28760ddcae090c7215265ccb79896cb2e725d4b7a997312e14d2e9a590af21aa53a46b594a6a7ab2df4d3255bd92e62f8cade571fa8525f8a7b3cf6712f25c7c9ea896f12ea192c4bb88b30ea265827b3c97b070a3d9caf18f151e9e07c40f796e29e9f3d3c4b893d512de25ec4ba864b321e25f44bb88b31ece578c1c2942b09c601f4b8f99612c5e093c37b8e5e9e9f3c549ea896f12f625d43258f672bc60e14a15851b0a2e643c4be897700fa138cb8f8f4f12f63c547b395e3070a07c40f796e29e9f3d3c99498fd172658bca165329b21e25f464d8f15181a4f545be95532dea2f349a49329202a25ec9c0827f09c601f41c292a51ece578ca1585170a363d3c8b7956534ae54fc888962722423a144b789750c9625dc4598d2b2e3e33bcd329031326a3d14760905f23223b2c5e6990f12fa326c4bd84e31ad658dcb7e8be130a65ca4999948d1af53b2ec87897d2e3e25ec1c28f672bc601f427192a527aa25bc4bb88b328563c5428b89750c965bd428d8f4f1d0a34ac9c08c9b181a2f348908b7d2aa64d24994901504fe45bcab29a572a7e4444b139a65206233bcc9a8f451d82417c8c88ecb1efa00fca288d7b324a1044cb090792b821d44ab990eaa8a3643c4be897b270209fca288c9b1e2a30349ea8b7d2aa62f349a49a572a7e444457c9a6520623d14677993526524054b13897512de25dc459936f1ece578c1c28d2b2e3e35ac84e933319664c1c3a8909116121e0c81999bb24b958be4ba875923c225b4383962f0baa440a8c8d1911dae6584ae083789d834f544b788b32e3e643c6b5897d334e0ef41f08cb31af6362c84e4f4fadea4f544b7897b12ea192cc87897d12ee22cc03e84e3070a4a949c0906302820fe41f283f120be3d3c760824f048a49947d8950f249a3abc722951513113c564bb93d512de3d9caf1897b070a4b54a154f67b21e3cd44be55e3a7aa25bcb8f95e312e625d432580bb321e25f44bd940922ae3e147b38f1533da5c7c9ea896f12ee57b474d55e3a7aa25bc4ba864b016a25b405d80b9017a643c4be897b09c601f41c2971f12ee578cbbd95e91e6a4a9445998bf28120db428b851b06de3d9c09d962f12e61c1c4b896f527166584d2796ad224245bc3a88f7d019a031cd44803f250a069c880571fb21e25f44bd99992e3e4b6cc7180b9017657a479a95b0a5b725e4c87897d12f65c7c268999927aa25bc1c289750c9625dc45999a725b601f49cd8f35254a502418f8376ae3f412c4ba590fb21e5c7c8258974ae3f643cb8f93d512de5d2c4ba595387fe5692b8fd71f12ee654c659897912f646044b896f500fa2f34c05909f1726643c9ea896f115a2df467795c10eae34ac1c2897317c639c487e8975181a192c85b97c722224cbcd498f6f338e5c344b68b0922fe641c758897eb20f3accc83942915f24a8c80d90e9282e4614799931d31c257ec7d392d120c664dc9b783ff24de68747f24f6fa7aa25bcc87897712ea5f1cca98979326e25ec1c293e72ee2491ab8fd90f27aa25bc8b4918112e25bd44bd84e32e3e25ec9ea896f16fa643c8c0995312ee326c6598f6f293645a44bc89712dea2f345c995530e5225cc5f190fd2f555c7e5be995312ee326c6598f6f29362e4c4bc8bcd2aa625cc5f190fd2e3e5eaec9b8975181a5f1c951924728524224bd54f6f92f64f544b78b7d321e460484f89712dea25dc8b48f6f32a634ac2718d691966602cc9b8cef2dee5e84d4d8cb32dee4c74d498e71265d6a6ea309a9b30923324c00953f26626a4c4ba974b2f8e1d8c92397212b1e340cca3931e9edf25d4ba58f6f23c22c22d4dc97b321e34ac2719a9b12f645a44bb990f326e4f544b79835248e5f1c4ba5a9bb1c257ecd4d57c7ae9638eccf696f0b2a7643c9ea896f32a625d28c0d3d512de643c456897520964602c87c973321e25ecccc93eeb21f643c4ba93d512de22b48c0524d92f6135c03e92a5249a5f1ac87c97b27aa25bc4ba990f29de475c4bc8815204a610a8ebc81523ad53beccc98e3070a53bc4bc88cd3459643e4ba990f12f260144bb590fb21e55546bd8c0d12f625c4b7a84d7179a427c5c993d516fa33bc69583852bc602e405d80b516124a3c759953f259a44447538d0321c66694ab290312c526574ccc98bf22f565764bd8ea721c6340c6778c0d12e25bd45e6909f27aa2df405a8b09251e4b34a9f911117263accaf184d7070a6694ab290312c5264a4695990f2aaa44a46bd897512de657465990e92932584ca0495fb1e6a3e9c6b495929d4f303484f89712dea2f349ea897b00fa135c1c292a51d4e643caaa8d7b12ea25bc746897b00fa135c1c292a5321e666419491669d1b6574659991f29325024746832920bd526605a8d2b15f2427c4b896f5179a4f545be8b092a7e44445c98eb32bc625ec26b8cef12e62f8c80d90fd2b12687cbe891851e66629ca28931d31c246c4a4c9362b21f07ac4b95555aaaa07ac4b9555592f6)) (q (ReplayFast.packedGroup 6 0x6874a409844a3ff4e24b15983ca50b247cc1e5a4992ee25ccd24928512ea134c0f584f9215a47fc972528592fa4a144be88cf2ea65cb2942c97912ea60144bb57539ec625d2b96c97d102a5cb44bb4f6b9efa52c47b58f6919da5d4ab9fc1eb2e7d4f264b981eb09f24f22c88d7171fb66a244b78e29007e68dc0e3803108c2644494259ff92ea195c38399ff2a8969264ba9a4912ed5cb6a5a99992e5a25d293fc96f334e57a40178ee2ad674364b598f0ea5eb56d44b94f279e4e5ca2ba9d8492ff5646ec8d897d2b6a25cac8dd91b12de25d4b7a824920965d4cba0897325ea44c493f9a272be645a4b0852f592e64524c8d897d2dea25dc4ba896f20965d4ccf6974125ea38ecb78897325d25c54aab95f32c22421cc5b916922863e049eb555792e613fc8a4955712f211fc1518395299e519cadf5753aea633b44b7897d12ea412cc8d96f519362f345bf955326924c2c6069015049235aca4989731ce24ba488896272a3a195c71c8b93315256f4c9a8e6312ea547432f991b0cc254c44b9927f3056530a731ce631a06644cbe290d9288e57b4584934722e63accc98979d1a1634ac868551d92e625d4825991b12ee547493f95f322c949fe4b7897d08ba09240a1817f24fe0724bca94e11d326b44ca199f532b60a7cb65551da09657b4905885922e5398e82595f322c95d4e4b7897d2dea01f4124975312e5646e4b7897d2dea09240a1897b1ece01f42719131323607fc731951ca28725f488f9483346e450ab44c96f02fe4ee2848c8cd212144c6898897caf4307acbd08f6919da5a24d048e50a82b5054d2a851f1dea25b4d2a96f5172225e4bb5897b282a6ad4d66999919da30344ba897723ca25c46588f21311247cc99b96252d1e6a54681959712fa35ac8c3897312f25dac4bd941533325bd44b889751dea25b4ac38399352a695497680b526b2535428e98892e6a25dca9988d72b2e25f41dd96251e4213fcc728edd0ea2114c21f95772d4a25bc8b19119027e68fc76651879af6561c8c38d2b12e65fac28c851d016a0e649ac8c9b222243bc993933d26565184afd934b0ea257acaf696392aee6a7c8e1993d233a25bc8f1833b3522612aacbc97912ee5bd44ba90d512e16a56bb5897b311225d4a0a9999352a1f3cacb87db0fae57ccb7a897112ee66dcc525625adea25d432b89709deb50544bc9a552ed625ec28f99991f5d47ce6068c9b20293ebeb7a897112ea3c849af98111f5d6956a0a89772dea25c44bc999912ea195c469920b227625cad5ad6f517224c8aa0ad41512ea6ad44bc8977300a25f4d2a973f12e55cf64b8973d23e63bd4b125415b56a5bd44ba8971349225dad5ac975356a3c84b7a941512e225b4383976b12f625e44bb95333022595c7b85ab592e66ad47eb90c734ce477c70c8e2108a24e7a7ebc97512f25054b7a8eb512ed5056bb5897b282a3f5caf9970112de43147268af935013f5e4bb96f512e225d4b808fd712f22be45c8896f16fa303490c941529a665fc7af9559161665f4bf49a80b2ff5dac4bd997f0b6625d4a0a98a4b2ff25dcbb5897b282a622495c970112de65fc4ba925f0dee5bd44b8864126e641cc3818e4d22be2be4d405073a82a25d4b80896f1e421bdc8395a81aed633b460696f52e0225bc5be9553350225c490c8b9129b625d4a0a93d530ba4444bfc8cb1282e34ac6b580b532fe6474d6695e112f625dc92f8f210dee534c4bc91e51a060e647698c9b28c26234a4d95fb3092342c83991bf0e0e25cc5f18b0b01263f04bfb9303315e48548ec975120f604249b0917726ca412cc63597f92ea5bd44b8926b0e1265fa9b9c9772dea25c44ba90d512f164764bd988912ea3c844b786f72dea25c4320897712fa64747af872d218a22fc31193730b664b043698f551e563ceaa0ad76b282a5bcc4b95415adea5c0405a977f2ed625eca0a897112ea3f5c81c5701ae0202d4bbf82cd2b826a144bb976b12f65054b7a897112f2500446b873d2f1e40e477c89730c5660ecd215039adea25c4ae0897712f2235c39e978f2ed625ec81c89732dda48f44be807f2fb55006bb5970112e65bce05a977f059a6a141cc897712f65054b7996ed09f26ad4a00923d2b3a690c4be937534f6463ca22807f01ba036c416844f08761cb4bed94191ced5c06b80839923be65244b95163a2c6024c4da839912ea5bd44b8897712f251e481590451f163df47e096db26d64b8406e93faad4b5bd44b888d312ea4f947c689732d4a538c27f8093237e559acb5cc0d2dea65aabf4c9772ed625ecc4497e912f241144ba96f512e2234c3a894272bf253b4c525701aed625ec4ba970120964712b80d6f512e225d4bb5897b2be6561c4bb89792a664ea49f280b51fc20b2cae0993b06c60e1cb8088d731123c8486a904b2bd658e4af6916d089225f4b47897323b63ce4c9e919d351a41f4c728ff12e4a46ac81582a91ef63b748ec9479233e18b4bee8e27027e521485c980725255c0605a84511fc1461eb7a8b9115f252aabf2cb9126455daebb59a212fca25d482596f512e2195cbb58f2112da1c1c8c3987f2e01461eb7a97e512ea412c4b889790cae3c844b697c90baa4d7c3838585230d5daeccc89752dea25c432b89772fca5dac1c298b529aa02f488d896cb16b25d44bb96f512f24914a1890c71d69) (q (ReplayFast.packedGroup 6 0x4de4695958523323eb4a2c8fcb2f9e3de4c6b91572f825624a47566382860924b31957a9db701dc76d52ddb49225c4b7a8bcd3016427c7b38fb725ba55b4cb0911f115622cc4be8d6b323625bcc548ee3346e35ec12481432a7e3ec40178c9b26623a7caf694f5112a25cc5f18979196643f4b8c942919da4af4d4996f71a563e8cbf195d329364cfca309149072a527c7b38973349225c4b7a95f3217641049249861296267dc96b549f9a066234a4f95fb1c464b5c750807730c13a86a7a89791ece25cc8a494671ef269244b896f502865c646768cb32dee574c7db95ed112a34acb11824924b2476475092350bae3efa750ccb312f257b4d2489712dea3d9cc46829b2bf65c74ce892d71d423634abf97389f4769244b896f5049225b405a82591f460e74a8395951f9a0344b5d59f7b092593aabfc8472e8245ca92cc9791ef2519c14d92589d3f69247db92dd2ada658445989712dea22ac4be9a3709a625bc771802f223e4f4cc5995e929063a7c124957f12e555b696e9a4912e25bd45e6980b213e2e4c7b395c1144e1d44b78956d111634ac4bc8cb32c4667dc60697371c3a02eca20804512de2df4954897d1ad244a430c8f291fa625cc5f18e7115f2687487e81eb22224cbc9919a93285256f4a0b984319da54141ca93c909f23a5464d93392aca526c5849a11309e521cc1b9310a55325cccfb8c0d3492602cc4097370ea225e464d901501764aa467689711fb235ec96e956d2c460114ae0839524b256ccb7a84d30a2e146c6598d2b213e2e4c0f596fd2fe213e4d449a3107d20f8c5f18e712792649ca038d6b1b164444c6294b1343e0c9468b9752ae6f67dcc4092dd2ada5bc47db9737290225cc28b851b22925664af497f0ab33588c3a88979072a57047c29a4912e25bd48a48f79053649648ec99d13512303484f8bcd17265adc58497272a7e4444c8f84f903d643f446588c3196634ac4458a271ece25f4942992b0e5a1864acc8f291fa62f8c9e495bd280e2494d0e8ed5282e3eb4a5c9237273225f45138f671e5221d4d248971280e1cb48dd9129250a35a43a88cb31a5647bc195880320ce5a649f095d70e0a326c9179753017a698a9ccd34d067e2df4adf8eb315f24e64c989309314e479c99f95fb2b555206cfb92dd2ada588cb788f850ea25704d2489712d6e25b28f3cd032c26415ad31d2a919d96446b7a81eb12de0924c8855ab9ece25f46b4912928c256acd3191e72e5e35ecd0e94811d9d5cde4b7988133ee145c28d92dd2ada588cb788f850ea225e4695888b2b8269244b883952e6e25cc8a48f79053667747ed91b912fa44a46b48f6723de25e41ca8c0d3492427c4b896f5179a62a4a9f9111323e25bc124949316fe3e146598b9303d645247bc829b33a25954d448b0929ee3acc676992f241e43a4bfd99311e655cde3a8896f33ee4b74ab696232de23e14695888b2b826924b9b8d0312f20e54606909f12e25bd45e698a92a7e4444c8f896f29262dfc65995c117263d9c97a93d3193635ec7bc95e92dee0a6c79e98fb2fe26774b2a8ced2e9e2f844b68b0928523acc57c92a32a0a614c86c988d2e5246c479996452496576cc4e8efb1e015cde9a68972ad6f25e4b2a96b72e6d46e67b38d7b343a60f44b9916922923b3a9a6c97d12f20e54d2489712dea3d9c0f5914909f23de47e5829b01166774ce8971d2b7e3a84ce0996310ea5202780cf8d1da967de96e956d2c465bc47c28751196625e4695888b0eb257047db9a4912e25bd45e6980b213e2e4c7b3937f1dc248d44b98be31ce225bc5bf98a922e6340c87e91492852524ca2091db10b2215c42383951ef24af47e58d7b33ee3c0414d932f3526022c049971933ba5c745848c9b19da56fc75996f71f1a614c9078c0d2e524d348dc8f3321b257ec6858fa7269e435cb228f0b23514b76ccc92dcb46f447c4599a36b08b61147b3537b9ece3b849bd52dda0963034d24909f12e25bd45e68b9325ba2c2cb93953f222225b47db927f19364e6c4be980519665bdc6b492cd2c4e02d4c718ced073a34ac7b3943534fa477ccd39a351ef63e149118972b34f25bc5bf94931d6640c4ae9949b267e5184cd393d1245257ecb4d8f33206d669e4b696b728cd4e6e82592dd161625b47db927f073a4e6c8ef96b728cd49fe8258c0d3492427c4b896f5179a2e4cb93953f222234ac7b38979196253acc0291e512fa35ac93f904b12f260144be84d31166669cbc38972a4ff25bc5bf949327a63acc64d927f325e3af4b7b949b1ed24cfca309a4912e25bd44be8c9b12de62549e98249016a632cc6f910d25f651fc4be84d32f0e2f8405a98cb312a35ac4bc91e5181a34ac7b39a212efe68bcbc58ced1d166124bc1903708c257ec8d091072a2551fea3f982ea5bb4b74825973f12e54b7696e8972a50b25f440a8f6710de4a1296ed04b349225c44be980512f252d416282bf305e604c606980b19364054659988130ce3d9c4559129102a35a46958941128e3edc84f90fd09f25d648a490ad27de58648b58f4925ba133c6768e6b1cd251acc1e97b71f0a35ec4378ed52cae3dec7c89421266e449cb21953f22225d4c58489712dea2f349518af931615d4ea4d984921d25feab21c2592c85480e4b896f5179a2e4cade920316125c9ac60d6f527a65104c6058459af6) (ReplayFast.packedGroup 6 0x25f47b38d7b343a3f648ff52b9a5722494917897312f263a46598f670e0a4f148f18c9b2ea548be9179699352e1fecb3e97fb25863ccc3f7990332614ae695c91391eae63f48ca5113a5ba25ccd248971275225f4c0a89791ece68dc40a98b312de422c695864b204a33b4b7a8b93250a63e44659323179a5ddcc748cb3181a427ca9f9111323e44a46b4917f22261bf49e291e319365d4c6bd8fd9237163f6b4c98fcaeef30345e695bca04b62cc4b78d2b25ba4ea44be8815302a25e4812864b16fa69245c997771ece68dc8f08b091d664224afd8c0d213e25c4b7a8e71222232cc5e697272b7a505cc058fc7352625b42ea897303d601f426b908b32563e0cc219731017650ccad58f37181a25c4b7a8bcd1726326c99195bd293542267b3897d346e3034d24909f12e25bd47389111302a32cc5e68b93102a5ddc8f08b092e4e56f4a0b897312f242247b3897d346e69244b89815102a5ddc8f0896d0baa25cc03e84d72116232c4bc90250c9663e439688ab250a1ebc2df839526aa5d6428b91bd1e52630c4238849124a1eec3ee88032d3263f49f05089ac2642249e496d1314d63f6382922ea37b69244b896f512e607ac325897920c646f4c7e9a89245e3c5cce891bf007e0a5476358b3a5ba3d9c9d4897d346e60544bc88151f0669244b8944131665d249058d2b12e656acafd929529ee33b294ad3a912fa605496e8f67346e69244b889731f0653dc96e8f67275225f4d1b8c0d2e924a54c0a8cb33492427c4b896f5179a54fc88890e9206e3ccc7738d6922521cb445599612b8262cc69594612d0e25cc87e9729292664c45f188152416232c95f9205250a2e4cd4c8f67196643a481b897928825bd4124897d0e5a5c2c64d995929366234c2487af1de63bec8928ef928d65adc8cc916903de04d472d5a9996126a64c358f1d21ea1ff4b87975ca1eb25f439689712dea2f345c990f5124a5c3c57c9706b0d73acc5bf917f0dfa61aabaecaf92e0d6a66d2489712dea2f345c98f6735325ca4c95975cad0f34ac4bc944119663e0cb7a8f6712da02d41ce80472d0e6934b858d7b193633b4cac901d293643a4b9795fb206e6234c2487af1de63bec8928ef921f24662ba4d2dd1ece4ea44be9a37181a692484f89712dea2f3432598a92a7e4444c0a991f16fe5d24c599493196644a440a8d691f062e4cab88b091d6640c4a0b9931314e65048f78d2b12e625e44b894411ece1cb49e494f719da3cccbfd8d7b08fe0a8c9c493f3321258aca2b594192fa60546598f67346e3034d24909f12e25bd4a9f9111282e629c4b981eb049225e439688ab102a0e54bac84f91a5665047998ced22a64fbc84498510a2e4082ca0cd6928c23d9c4be9a371a0660544bc9a4912e2510440a8f83206e6504afd8d7b2b5611fc9e88f6326995a1eb4393d11ef153de27c89792eb20e54b7a81eb28820924abe93ef29ee473c7bc94670a2e6a247475a759a065f14a235571a5ba3d9c9d4897d346e3034d24909f12e25bd45e6864b31526054c8f9749316625e465991291ad20e7405a8c0d3492427c4b896f5179a54fc88889732b7a0964ab89a751af65e82d26d57d34995e86a0b897304b25bd41248f671a56518464d901d29365cbcbd095fb311a47bc9e484f901266a2c7b558b3a52a4b749d49a4912e25bd41248f6712fa68dcc0a8cb33016427c4b98e71181a44447e39a93282e4cfc64d949aa52b69244b88c0d2dea2f34ade8b93264568deb009734a67f5e8499f4f0fb26a3c3a9d4d3a912e538e6d2489711c7268dccb0548392de447c4559483252a62ca9d4d3a92e7e415496e93a9312a69244b896f52b6a35ec26996fd2fe225bc8488979349225c402296f503d638ac5be9a4917266994127896f212225e4d248971008a02ec459864b32c232cc6958b7d2aa63034b7a81eb21fa2f3484f8b931ece5e7ca9f911124ca145c28d896f0c9625e4d448f16a4cb46f49328af919365744b7b8be32b7a526c7b499272a225ca49259675206e46c4d3196449c5738aca589a49172625bc32597170a2e146c4599091196625e40f590fd15f261f4d448f16b0fb303484f89712dea2f345be955317265e7ca9f91112b7a2f8c6958f6729ee649c676951121d25ca47999037236261f4b225055b49225c4b7a93a909a607acb7e92dd312a25bc459864b32c242444bc9055196630344b896f5179a427c5c993232a7e4444c8f991119365bdac88cc0d2dea2f347b38f37193656f4a4d4f379ed24cfa82ac96f2ba252c4a1990551e6d5c5e5be9a649e2f6584ae08f1722762272bf8d2dd27523e0caf497f0b12b69244b896f509a65bf40f58f830492050cc4a97152e2e644484889791fb65104c608e29007e00c4af4851b25ca6a249e0820f28363f0c23599b0b2233e0cc4a9a4912e2134c85697f12276146caf49911005e25e4cd588cd2b914deec4a98c10a3664429d4da4912e25bd487e92dd1dce3e0c5e6980b213e3d9caf6937f27525cd4cf68be31ce225bcc54937b22d2550c8b999a9285209240a18c9b1ad6646cb7791db327a340c95e93311af633b4b138edb2cc601fcbd489712dea326c4b78249179a62a4a1499ed21fa3d9c88f88a5346e3b8cc3080c901a259242ea97e31a563d14ae997cf2f8a478c8a78705271d5ea6bd4897919665104c7496f72ffe)))) (q (q (ReplayFast.packedGroup 6 0x25f40a192dd08ba5bd44b898891e4225dc124896d29960b0c1ce80b529fe195caf9993b1fc2024c96a88cf08a658e48e19227233a3f2c06b959b22ae43748ec9278a1535bd44b8988912ee42a4825973526d163d61ce8381069a63d2b32d66512e55a46b488972aa4f25cc4be96f512de549cb44544f92e63df4a2798d4af4b25ccb3897a52b4167ce4b984f133e5489690b8f79244a63ea712ce251c524542bcdc96f04921174bcd57bd979a2be44b694d316165ef4793543b859650ea70cce191c3638749bf9876af2f050c12497151db65d04bcb5781a81261fcba09762a81b09140e98119281945368ab914d00e25e047bc5171a1ae3d0a9bfd9cb26fd412ece5904aa1b7672c86d5471b39651c2b06d9cb2c1968dece59a36ae6b672cb9a5041b3964102cdfd9cb337d648ece5937eaa67672ca994fafb3963ebac05d9cb2095654ece59952abdb672caf6534bb3964d2a86ad9cb21a955dece59576b497672cd255249b3964922bb8d9cb2ee14d9ece59366a2fb672c8be59e3b396678a7b8d9cb1ee1631ece598c69e87672c7a157d3b3965f4acd1d9cb33456386ce5894912fd4946ce59250a4af672c92b5371b3964dc296ad9cb25a95986ce5882712fd6a8ece59aa2ab4b672cad25779b3965de2cebd9cb33ad4fdece593f6b3fb672ccfe54abb39620744bf4f9bb3963e6acd0d9cb3341491ece59246a33b672c8ce5981b3966602a7fd9cb29fd409ece59026b117672cc4557c9b3965f22b1cd9cb2c7159c6ce59670acd7672cb355531b39654c2a84d9cb2a1151dece59476ac3f672cb0f4ee1b3963b8279cd9cb1e71685ece59a16b113672cc44593db39664f2cf6d9cb33d957cece595f2a487672c921510fb396443ab00d9cb2c013926ce58e489c77672c71d4f21b3963c82807c96d29a62c2c80794ab2cc22dfa8a8c96f2706454281bd03731c225eaacdd59b225d4d065c9972712de2dfc9a0596b97c665aace5c9753396602c4bb534192e22e4ca499340b397147ca5b897912e6147c4bb99cb324602ec166897506e245c48638eb4b397147cce598cca1b725dc038807700fa668c4be95f320824b7441683c7078a485c86d98772f463e04aa196c52fae25e4a9993752812531c7709173329649ac46690612d265b0406d8372ad274b74beb89790e7a25dccd195f3208225b4b4996f512f642ec4be5693ad263bdc8f55471a08257cccd1897d2bda39cab06d5f320825834cd1897d349225bc124814308ba598ca3892cf1db64aac038995b2966661c9f196fb1f0e3a2c9c28e36adf757cc820960d334625f44b7966300e2692422e81432556092476d92cf296625dc9f18e8b1f0e51c4b7d87531dc2477471b56fbb34625f4d24896f08ba57cc820960d02864aacb31807104923b6c96794b327c63a2c7c3897732b651c4b7d91830f0a160c3c08ee1237e4fc28c1c7970e7a235c71b87072d26460ab7dd5f320825834cd19a4911ae5becd3589772a6657cc820960d334625f4d24858320463b844b992511eba20b4c6899870c824b2c4b758d192ee54cc2c18ee112e64764b7d98d12fed69ae4b6839934d64ab405a90df12fa25bc124814308ba59ecb319471259e3df473f928301b6451271bc96d016a0e641bc8e3701b63f547be52cba772549e03b9662a37f25e446b873d237e549c4b992cb23b25fda96ec977301769244b896f5179a602c84f8f6725ba3bc47778eeb1f0e20a47a587571a0648c496e875710523e1cd2489712dea601496e875710523bbc7788f8312de192c74d8e89128e25cc8a49880b00b25e4466980530d225f44598ee309a625bc017899d02864f4cc178e5b31ae57a4a415231a6fe412ca99953112e62f8c738896f315248c44bc8cb32bb243f4c1295492852050c71c92bd03ce4f346bd96ad2a1a326c9979a931a5633b4a5896f523d20f7cce054b1af8a52c48fe8c0d2b793e0ed2489711f065d64d2489711f06619c7418972b0cf4b743ab98672c4669247c18f671e9620a4894983d22d264244b9575992fa3a0c4b9590992e25bd4124813503de081c0bd815712e264248978295072a5d6485698470a2e67c48ea51299ad24b743ab98672c4660146599129349225c47c193d11af65bd4abe8ced02f607bcc05909f10ea21cc6958c0d12e639c427c81573212670488892032f8a50cc9979a9319365d4a7c1da4912e24b747c38973304b5104c1252ddb49225c4b7a8bcd213e2e4c7b392dd1f064ea4ccc904b1a563034b0c896f16fe62a4a4982492a7e4b34888973f300a25e46599a9312e656f49bd94171ad246144b8897930c669828c2cb091d6664c48c298a7267e5184c4b96f51ece55f49e88ced24523cccb27573f92e625f49d4904b33325cfab0cd2dd2752412c5098941128e3e0c4b99881b33262044598c0d1a5669244b896f53016427c5c98f6703d6586489d973f09f242b49f79813236e226c4be8d69250a64acc22916b099e33b44bc8cb3225260f4c6194b51e9263a4bac88752136418c71a8c9b02ae3e4457c90152c864cdc584953f262e4444c3297532626562c115990aa7534b747c19a4912e25bd45e6909f17263d9c9d4897d1ad24a1440a91290e5a60544bc8cb3346e3034c59896f0c96422cc7c8d2b1196409467693232a7e647c888977721d225ccc7485d52e2e444c78c8f1d2572) (ReplayFast.packedGroup 6 0x50c1248707349202f49f8917d29be54c40648f5d2cc96226c708971349262244bd900f0e0e3c84d6280bd1ee16226af69889324625bc92b9026b113638432b8970a4af25cc7909257072a622480798e112e21c1cd2482c330165f24467988b238645fcd508faf26be5cd492194b52a62400c22984471f0a66048ec85e10bb63f743649a8323e23a947bc50279e42403cc7089710e0e409c1ca98893492648c4b7845d12ee0b0cc059639119e622c8bf9aa12d1e3ebc9af9735327a3ce492194b52a62400cb88995933965122cacc453088e66048ec857732b2597cad98f7f31e61c9c95858e1b1c24f9c4b794b725aa25dac70d2dd12e94f9e4ba92dd27ce25ecc709ac92c0225d4beb817f0492443ca20911f2ac225cc72598e1221e4f9c4bd897533465bd4d6496010586447c22e843924c64f34990544192e6392c28c98e127ce25ec4ba9441346e668ccfa83952fae5bd44bb817f08ee0b0c985900f0492453c8a882952e3a42d4adf9281250e54cc8318fb127ca6604a79912a9c970b0ca5a5441b01625d2b7ad6f5333252dab7ac97301165bd4a2093e712f663844ba99a3221e6b24b008e4b2e26667cb6c530b92ee25d4c05897326165bd44ba93e712f66384a208249295608b403b808b3346443c72591f8a95725cca55930b12ea4f9c4bd98e135925804cb382c33346443c84f911f24c621d4ce08f7d087a4f3284fc9731a564f9c4bd930b31c25bd44ba94413346340c8a494ab1ad230345e6909f2fae62a4a9f9111259a56f4b148b7f32ce05fc1618b9319da524c124914f22a25f14c949461279a582c6bd8f49243e2c2464d8eb3326a64c4d3a979d2bf6342c8b84f4992e6452498582c327ce25ecc70897533464f342268f48a79b25cc14a8395279a6094b8e8e9d2d8d52ae4b9930b31c25bd44ba93e712f65f5c161944108ba52acbcb994322a15e5ebcb8972b1c325ccb7a897527ce25eca20897d31c25984bcb8973058625d49f3897b2fae25f422e944132864542bcbd7972e2a57cc0458e4ab287650c1e298faa6174b744ba53e792ea4b74b7a969112fa443c9f39999296d4f9e4b996f52d2225f403e838527ce4c2c92391692cce04f4b38905312e6672403e838512ea403c1249967313e525c38380bd30fe19fc91d530b981a326cb7a969112fa4f9cce48b0933ce2f349a4930b202a0b0c4bb807d12ea403ca49944104925d04cf68e3b334239c488896271f123eacb1d8f871dc23884cd18cef32be5bd44ba969112fa668c7c39657070a6afc829971b289d657e5c9995f2e4e620c8e495bd1e1e2be498b595f92e60b0c1c2963b32be5bd47cc82492e82452cb2989751f0e3b848078e3b2cae01f4cd099ed02fe11dc4bb910923b25bc47db93d91f7e3ec497380df2ece44fcc6d9472a62f25cc6958d6928c22f34cf393491ce24444b9395bd326a2f8c4be90fd262e64c4bce90372bf64d9c7db92d52f7e3b245bf8cb32fbd38864b98e2105865a444be82492c1657f4b2d88ab26de658cb9191692db13c3e4ba8f0f334633bab1dc97312ea4f9cb1d89732dea25d4a20969112fa4f9c7c482492e8201f4cd08385342e678c7bc9409295a3df4bb899d6ac773b84c1289732dea25d4a20969112fa3e24124974122963e6423b82c312ee01f41c2900f026a4f34cf197232c7657cccaf8e972cba6a247ca838f23920d74ce8843925425564b8880c526f93e564b982291f293e264b99741339201f41c2900f0492659c0188f891f0e685ccf190289f1338ecb2b8ee1313e6afa9f3c97302fe11dc16196f500fa09244ba93e7296e3e24ba095b912e666841ca83850536677c723803101bd56e6c128135279a5c8c21c95b89f1325cccfa83952dea5a444be93e71f3211dc4bb807d070a3e2427889b12b9a59acbd297792cce0d0c191936f115604f4cef9953281a4eac43a991513113e264b99ac5016a25d405e839508ee0b0c03e8385201e09247c48135027a60947a0829b1f96659ccee8fad0e0e43ea7c4c9731f125bd44ba9ac5017a67d4a5b83951f3205fc23b82c3201e51041249667324225cc0bf8975201e659cbc48ffcb2435c8c8ab829b1f965c7410b830d3242606c383843927d64542a69d6f12849403e96e900f089a25b41ce80b525ba0b0c1b8500fa5ba25b405a900f358a25ea807d00f324625ba807caf925ba403c606896d29a62c2c854896d33924b72854cced215265acc3250a9a1523b74695897325ba25f4cd1896d073a532c04995471af602d475b9ac51a06443c6b48af9234e2c2ccf3901f181a2f34966953f222258a412490fd29a654bcc0599231c962f8cbde97d12ba65acca30959b1a562f8cc91980b12fa668c6818e2f34ea57ec7a18f3328dd566eacd956500ee47e44bb55659a562dfc5c88f7d2aca3e3498490571e6657ec68591ed1e853b764b990a904924b74a978143301657b476e9041334657cc92499cb21754926739924932593b764b999232bda602c0a192dd08ba3a64124896d29960b0c1ce80b52a5e3adc049914912e23b74467865726320b0c2239944a633392cb8a931912e60b0c05a95391e7e5c24229973901b6489a98cd31927c64534bc292811efa3e8414a99f312e625b405a8eb712e20e7475f9a4705f64b7c7f159f3b3e663d428e89889c9725ccba08e4b22ad42a6c0589732152)) (q (ReplayFast.packedGroup 5 0x25dc75a88ab087e114c71299bf25024624b3355c1a1aa4b544bb50d5a1aa25cca0a900f12ea3d9c8a4913312f60e141b993752b824cd4a1d9157248a25b478f807d2d225c14bb1896f12e2093cb9d864131c21c1ca8450d592fa25cc4ba95a51ece4524899897b070a0dcc9ba8977266a50ec8ab90d512e2055cabb8451301225ba86ac9752b4a43544bb513392ea44cc32595a512ea50544bd896f2d2225f44bb90d512e650547b390f312de6524ca7897b2f5e50244bb93a526de0a7cb48897d09fe0e144b89a0f1156443c43a96e520c6429a879c9752266192ca0a89751a564fdc807897b21e6303405a8b0933ce4d24899953f222233bc993961329d6438c68199292bf63e9ccfe8d7b12de5a447a18657306a4d0493650f3ab4a25d480799fd12ee02d44b6904121e625c479a897d221e4dc49289790b3fb602c4ba513392ea44cc05a896d33fa1c1c4b88f352f0225f2899d80b12e93cd64b980bb01723cd47b359fd92ea602ccfe4f359e6a44cacfed5a533fa25f4bdf8976af035694bdf8976b3fb5054cfe897b00fa3cd4bc058e1b01625d287ed0fd12e54fde5e69415a01e5052b2cd00f196156968078978a0c7418c4be95a52cb24dbc9fb500f92ea403cc70897134923e144bd9ac5017a6a8c4bb89753016403c70c897d31c225c4d3993690eae67b4aa24f8592ea602c70c897d31c225c4d1b897726d23e144b98e1912fa25d41ca992312de602cd1b98e112e26924807870721aa69cc9b49aa3355a5d348ec9149088e532492c54d392ea5514cf694d29c3325d44b998e112e2692470c94b52292485aa5ad4b529e625ccc4494b531c225c4d24992312de5d04b8a94b71c9238eccf68e1912ee692c9b48973072a5a444bd814308ba403c16198e112e2114c22396f1284a3e1ca3b914d1f923df4975925aa9e725ccc449149324625bcba097151c7667b4c70897134925a444bd8e19028609244bb900f0e0e54cc2c294f327ca40d4a12940303063ec47c7922522ea6062a5bd8e112e252dcd2454b5b1c225c4d2482c3296a25ccc7089713492648c4b798892d2225ec70c900f0e0e66649af94df22d23d74b9a92432a62233c801844733fe3e148ec839522924742a6fc97331c225c480799233112537c9af896f2d2225ec0a182490e0e692476d93f112e66224c91896f2cc601c412481431db65a444bd900f31c225c4d24965712e60e54c44992312de598c038824902863b6cc70897134923864807870705863e14c0886510c5a3de4b7196d3053663ec06d8fdf1efa076cbcd5657aa62595cb0f8f87240e61da9f8d3f122fa4ee4a98961ea9bf4d7c4b7969112f6) (q (ReplayFast.packedGroup 4 0x61dc0a1817f226211741e28f3f250244bca9381c909b64e0a9fbd3f721fa59644ba95a5201e505486a8d2b301651c46818d6b12fa25c45c888d30cae3ecc80099232bda25dc4b78b7f17c639c464d91e50ea25a4499888a12d1a33b499b88af2f5e5f94a1492bd264e5c7c9368d0b1af664a499e988d1a2e3464a48973d28c257ec3fc8f9b2b0a2c2c9a58eb3181a65e2c94d65921fa4fdca0a8d2b201e25d4ad297af1af651c4681897112fa648c4b7969119da2e445f189772fca5c7c9368d0b1f6639c4a1492bd264e47948008c9b26624cdcc058d6b32525184a2395fb21ae631c9b2936120f64d2c9fb8975324625f45bf896f12e2362c6c6843310f65ec460692c932615c7e9fb90fd2e3d5ebe86a8973201e56944ba897d324625bca38914925ba25dca998971301613fcbd7994930ee0a7cb3f896d1d6a604486391df08a6534a9c1c973038a4e0cb29808b2a460454971547192ea4b744be947112e2432c4ba95a512e64354a0a98e12be64104c9195ed241a39ccb0650cb92ea648c4b7560dac1a432c1e283c730ed51c64ba992312e6505486a897512fa25bca38952721b6598a86ad41512f64354ae0969112de4b544bb55c192ea56948078973282a57044b7897d221e3d9c86a851912f644cc92283851e3e4d64a18839700fa) (ReplayFast.packedGroup 1 0x25dc86a92dd12ea5694c059a37119a54ccbe952dd92ea4b744ba992312e645249fb897d2e0a4dd4cfa8e9912de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000004000001000000000000000088410000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000004000001000000000000000088410000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000004000001000000000000000088410000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 82, 87, 91, 156, 182, 218, 231, 235] 0x88004000000004000001000000000000000088410000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
