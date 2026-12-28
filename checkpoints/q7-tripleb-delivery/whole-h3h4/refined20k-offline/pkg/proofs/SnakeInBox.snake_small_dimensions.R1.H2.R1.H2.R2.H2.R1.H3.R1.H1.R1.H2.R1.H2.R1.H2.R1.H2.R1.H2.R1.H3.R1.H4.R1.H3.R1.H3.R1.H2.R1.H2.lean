import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xdf5b724c)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x145e84286)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11161b434)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xfadee25c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1696cb29a)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x12de54278)) (leaf 0x1b635469853)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xeb5cf252)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xca13422843) (leaf 0x1488e0)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11e635270)) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742681d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x105e04262)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1816fb2a8)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x13a66d4d8)) (leaf 0x10e1dd)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 27 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 21 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 24 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x128820)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14c691520)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x116e2626c)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xffdf83ee)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x173ee02a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x134e624c2)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12c828)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14b866)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x125e44274)) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10c611266)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2b3)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1428d4)) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 33 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe2dbe24e)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x148e8a288)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11462126a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12f82e)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14f8ee)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x132e5e27c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xeedd63aa)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xae12423843) (leaf 0x15b6af292)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12263d272)) (leaf 0x1b232462889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x10960b414)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1568fc)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1418d2)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 14 4 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 28 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 17 7 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 32 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 25 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe7dc8250)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15069928c)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11a62d26e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x102dfe3fa)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a6ed2a4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x137e6827e)) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12d8aa)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xda17426845) (leaf 0x164ec2298)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x129e4c276)) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac31843) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e615428)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x142e7e284)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 51 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe05b9370)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x144858)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1358ba)) (leaf 0x1762cc5589b)) (.fork (leaf 0xb215c2a849) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xfbdf03de)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x16bed029c)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x13065927a)) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219c32849) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xed5d3254)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0xca15424845) (leaf 0x149862)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x139842)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x107607262)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x184f022aa)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 21 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 24 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe65c5388)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14d693524)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11862926c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x101dfc260)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1776e72a2)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x136e6627e)) (leaf 0x1f63746d85b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf4de2258)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xb212422809) (leaf 0x1626bd296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13b8c6)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac32863) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10d613424)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2bb)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x141e7c284)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 29 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 23 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 56 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 19 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(start h 5 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xe3dc024e)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x149e8c288)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x11562326a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xfedf63ea)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x150870)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x133e604be)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1b435863) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf0dda256)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x15e6b5294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a8c4)) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xbe16c2781f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x10a60d418)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1578fe)) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e675282)) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437831) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 14 6 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 22 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 18 4 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 25 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 40 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe95cb252)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15369f28e)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11c63126e)) (leaf 0x1aa324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x103e003fe)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x17def42a6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x140850)) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xf8dea25a)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x165ec4586)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12be50278)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110619268)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x144e82286)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 30 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 23 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 20 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xdfdb824c)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x146685286)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x111e1c436)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xfb5ef3dc)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14e86c)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12f65727a)) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12a8a4)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1576a7290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11f637270)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x106605262)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xe615429813) (leaf 0x15587a)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13ae6e4da)) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 24 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xe5dc4250)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14ce92522)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11762744c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x130830)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe214426849) (leaf 0x176ee62a2)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13f8ce)) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xf3de0258)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x161ebc296)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x126e46274)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10ce12422)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2b7)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14167b284)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 56 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe35bf24e)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14968b288)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x114e2226a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xfe5f525e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x16fed829e)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13365f4bc)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432849) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12b8a6)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14a8e4)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12363f272)) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x109e0c416)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xea15429845) (leaf 0x188f0a2ac)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13de74282)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 14 5 (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 22 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 25 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x129822)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc611421803) (leaf 0x14785e)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11b62f26e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1035ff3fc)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xae15429843) (leaf 0x153876)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13866927e)) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xf7de825a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1656c3584)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13c848)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea19431845) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1348b8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae15c29817) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1438d6)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 30 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 20 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12789e)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x148689288)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x113e2026a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xfcdf225c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x16ced229c)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13165b27a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee5d5254)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12163b272)) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x108e0a264)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x185703604)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13be704de)) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 28 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 21 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 17 6 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 32 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 25 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe75c7250)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1468dc)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13783e)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1025fd3f8)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe214426811) (leaf 0x152874)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13766727e)) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xf5de4258)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd214424809) (leaf 0x14c868)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x128e4a276)) (leaf 0x1a233c64851)) (.fork (leaf 0xd619431823) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x10de14426)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2bf)) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14267d284)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1d439835) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 15 6 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(start h 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xe45c124e)) (leaf 0x1021fc3785f)) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1458da)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13683c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xff5f73ec)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x172ede2a0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1346614c0)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xf1ddc256)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x15eeb6294)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x125643274)) (leaf 0x1be3446788f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x10ae0e41a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18c7112ae)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x13f677282)) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 14 7 (by decide))⟩,(up h 63 [64, 55, 47] (by decide))⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 18 6 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 33 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 25 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xea5cd252)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xca12422843) (leaf 0x1546a128e)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1388c0)) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1318b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x154878)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x139e6c280)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12e82c)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1686c929a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12ce52278)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x110e1a268)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x145683286)) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1d432835) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 52 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xdf5b736c)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x145e84506)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x111e1c268)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xfb5ef25c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1696cb594)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13d84a)) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12a824)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xca15422843) (leaf 0x156ea6290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11ee36270)) (leaf 0x1ce324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x105e04406)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x181efc2a8)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 13 4 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 52 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 31 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 24 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1288a0)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14ce9228a)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11762726c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1005f93f0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc214426849) (leaf 0x151872)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13f84e)) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12c8a8)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa212423809) (leaf 0x1616bb296)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x126645274)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10ce12266)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2b5)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x140e7a284)) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 22 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 33 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(start h 2 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe2dbe37a)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x148e8a512)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x114621440)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12f8ae)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x16f6d729e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13365f27c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12b826)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x14a864)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x122e3e272)) (leaf 0x1d236464889)) (.fork (leaf 0xfe17c2d857) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x109e0c264)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1887092ac)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13d673282)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 14 4 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 28 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 25 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe7dc838e)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x150e9a28c)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11ae2e26e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1742d855) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1035ff260)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17aeee2a4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x137e684ce)) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xf75e725a)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1656c3298)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x12a64d276)) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x134838)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x142e7e4fa)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 20 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe0dba24c)) (leaf 0xfe1dc39837)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1448d8)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11361f26a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf21642b855) (leaf 0xbe16c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfc5f13e0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x16c6d129c)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x130e5a27a)) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32829) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xeddd4254)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xca15426845) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1398c2)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d857) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1328b4)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1857032aa)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x13be70280)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 59 [57, 63, 27] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 28 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xe6dc6250)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14685c)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x118e2a26c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1025fd260)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1776e75cc)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x136e664ca)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf55e3258)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb214424809) (leaf 0x1626bd578)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x128649276)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619431843) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10de14266)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2bd)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x141e7c4f6)) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439835) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 15 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 19 6 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 34 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xe3dc037e)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x149e8c516)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x115623444)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xff5f725e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1508f0)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13466127c)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1b43582b) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf15db256)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15e6b5568)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x124e42274)) (leaf 0x10d1cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10ae0e264)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18bf102ae)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x13ee76282)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c434851) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 14 6 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 18 5 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 25 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe9dcc252)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x153ea028e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x138840)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x131832)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17e6f52a6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1408d0)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf95eb25a)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14d8ea)) (leaf 0x2023f46e8bd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12c651278)) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x110619430)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x144e82502)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d42a835) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 46 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe05b924c)) (leaf 0xf21dc33837)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x146685508)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13583a)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21642b855) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xfbdf025c)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14e8ec)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12fe5827a)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xecdd2254)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xca13424845) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11fe38270)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x106e06262)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1558fa)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 13 6 (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 17 3 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 24 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe65c5250)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14d69328a)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x117e2826c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1308b0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x176ee65ca)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13666527e)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xf45e1258)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x161ebc576)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13b846)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10d613266)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2b9)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14167b4f4)) (leaf 0x1e639471863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 56 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 19 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xe35bf37c)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14968b514)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x114e22442)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xfedf625e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1706d929e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x133e6027c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf05d9256)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x15deb4294)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a844)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10a60d264)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x15787e)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13de744e6)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437869) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 14 5 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 22 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 18 3 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 25 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1298a2)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1478de)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11be3026e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742d84d) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x103e00260)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1538f6)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1386694d0)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1da1b435865) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf85e925a)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x165ec4298)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13c8c8)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10fe18268)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x144681286)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 30 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 20 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 42 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xe25bd24e)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x148689510)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x113e2043e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfcdf23e2)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14f86e)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13e8cc)) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21c434865) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xee5d53a8)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15aeae292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x121e3c272)) (leaf 0x1d232463889)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10960b264)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x15687c)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x141852)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 14 3 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 43 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 28 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 17 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 32 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 25 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xe75c738c)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14fe9828c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1378be)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x102dfe260)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1528f4)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1376674cc)) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12d82a)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xda14426845) (leaf 0x14c8e8)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12964b276)) (leaf 0x1c234467851)) (.fork (leaf 0x1c61ac32863) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x10e615266)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x63e)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc32855) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(finish h)⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xe45c1380)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14c69128a)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1368bc)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2981b) (leaf 0x1f636c5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xffdf825e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1736df2a0)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x134e6227c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xf25dd256)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15eeb656a)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x125643484)) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1338b6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18ff1862e)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x142854)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 14 7 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 18 7 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 33 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xeadce252)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x148860)) (leaf 0x1ea3cc698b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11de34270)) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742a81d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x105603262)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1548f8)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a66d280)) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12e8ac)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x168eca29a)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12d653278)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11161b268)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x145683504)) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 16 6 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 39 4 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 52 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 27 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aba64cc5690e36159a64bc1ad07d1325655e8bd7157d324e27d84f91775324663286409917162c6454c8f8a1e1cbc28a4c8d8e160c8a645c589177532260c78694974f2e9c5df4c87840a1a5a642c2010d2d320e26084c918213206294850e98ff16345dd4c7d8d3231ec382828e98f70a4c34c4c7989ea1a8263bcbd7083131d6097849b0d3930561b4836f182a1a82639c6590c8531c609981ec98df1a5425084d698db0c341848bbc98d712b462d4c6997b619cc31986630cfd319e2b287330acd31962f485eb1775318e33286a098bb167462e4c618b7616e43564c5f85a20b4c5dc4c5d8b3e2efa62dc4a10bd6124a62cc69509be1c8c26c4c5781f603f45de4c55881e0f8a629c53f0c3e17ca628c1ed0dd207a2627c36f0bce1a72626c3390d212e9634d8591174a1652625c2c1057a2ee2624c299053e2ef2623cadf15dd30066008954988b30044a94c4398022542620cc01129d30fe600894c97fb2ff44364c3d97fa21aa61dcbfd10d130e65fe8866986f2ff44324bed97da217a61acbed10b930ce5f6885a98632fb442c4c2f97da215a5efcbdf108130b65ef883e98572f7c41e4c2997be20ea613cbdf107130965f587e298472fac3f04c2197d61f7a60fcbeb0fb930765fb87c097e32fc43d84c1b97e21eba5f9cbf30f452f9e5f987a0971b1e4c5c68be70f0930665c68780982f093c2a0869c982b19942a586129827021c1ae80ec98231a5426f871b09b9303e348803f019d30361658bb89817127426e4c098d320f2c12e828c980f123424786ac980b259c4b48c038a9a097c34c4c0192922f1c4a54bff83161a52588c0ed162203ca5c7c17309a12f8e13a8b1904f92f7615a830904a20c025efc835178a20da5f6c85310aa2fa6253813b0d292f9642186e310892f86437887117df05740b3869309661a525fec861179a218a5fac0dd10192fee5fd881d101a2fd45fd8bf917d620745fe87d30fc61fd45fd881f0ffa201a5fac7e70db61fa25fec80d0f921b443e54bfb97f62ff45f587e517f21f5c5fa87c717e21edc5f78be117ca2fa45f68bdf17ba2bb4575874697bb2f743aa4bdf97be1d8a5f6cbed0ed92fa65f4877a97cb2f943c54be197c21e6a5f7cbef0f512ff65f58bf917ee2fc45f987f90ff61f9c3f487e30fa61f543e487c30f621e8c5fe8be717c61e0c3c2877f0ee62e3c3b84bfd8f2603943c64bfb8ffa202a5c6cb8d0ede2f043b84b8d97c61dca5f5c7d917961f6a5fccbf717ea1f125fbcbf717f22fac5f38be30f2a1e5c3c787830f0a1dfc3b98b8d0ee12fe65f987a497ef2fc43d94bf597ea2fcc5f787a697eb2fc43da4bf38f3a2f243cf4bf18f562f0c3d64bef97c22fac3cc4be197ca2f843c44be597d22f943bc4be997da2fa43b54bed97da2fbc5758ae90e892fbe5ee875297db2f7c3b04beb97c22f9c3c34be197ca2f843bb4be597d22f943b44be997d22fac5748ae70e852fae5ee875097d32f7c3af4be797c22f8c3ba4be197ca2f843b34be597ca2f9c5738ae50e812f9e5ee874e97cb2f7c3ae4be397c21d945f18be515c62b8439e4be597ba1d2a5f1cbdf0eb12f865f08be315ca2b8c39f4be397ba1d325f0c75b17bf1a343ab4bdd8d121d225edc0090e2e002a5ecc0090e2a002a5ebc0090e26002a5eac0090e22002a5e9c0090e1a002a5e8c0090dfa002a5e7c0050d7a001a5e6c0050d76001a5e5c0050d72001a5e4c0050d6e001a5e3c0010d6a000a5e2c0010d66000a5e1c0010d62000a5e0c0010d5e000a5dfc68f0d161aa25dec68d0d121a9a5ddc68b0d1e1a925dcc6890d1a1a8a5dbc00b0d0e00225dac00b0d0a00225d9c00b0d0600225d8c00b0d0200225d7c67b00152eb6337800a975719b40054ba98bb2002a5d3c553000d2e962a880069747153c0034ba18956001a5cfc4a9000d2e762488002973711d40034b9988e6001a5cbc471000d2e5622f8002972711740034b91888a000a5c7c44300052e3622080029717001c21f80049713001c21e8004970f001c21d8004970b001c21c80049707001c21b80049703000c21a800096ff000c219800096fb000c218800096f7000c217800096f3000c216800096ef000c215800096eb0024214800a96e70024213800a96e30024212800a96df0024211800a96db107c0044b6b883a00225b4c3db00112d9e1ec800896cb0f5c0044b6387aa00225b0c36100112d7e136800496bb09ac0024b5b84d200125acc26700092d5e132800496ab098c0024b5384c200125a8c23700012d3e11a8000969b08cc0004b4b829e00125a4c14d00092d1e0a58004968b05240024b43828e00125a0c14500092cfe0a18004967b05040024b3b827e001259cc13d00092cde08a8000966b044c0004b3382220002598c09700092cbe04a8004965b024c0024b2b81220012594c08f00092c9e0468004964b022c0024b2380ce0002590c06500012c7e0308004963b017c0024b1b80ba001258cc05b00092c5e02c8004962b015c0024b1380aa0012588c05300092c3e0158000961b00a40004b0b804e0002584c02500012c1e0028023000d2c160028021000d2c0e002801f000d2c06002801d000d2bfe002801b000d2bf60028019000d2bee000801700052be6000801500052bde000801300052bd6000801100052bce000800f00052bc6000800d0005) (ReplayFast.packedGroup 6 0x382e28886969c13143434b4e078b2e1a6a702c5930d3531a62e58c689c072f1c11c4e018b2a1a6a633cc670d3137fe1bf869c9bfb2f1408b4dfb85b61a6a6fcc2df0d3537de170869a9beb0b9434d4df397a60d8a6f8c2e30d3537be5e180689bdb03343484deb81ae1a426f4c0cf0d21379e06886909bcb03543484de3978200b26f0c3850d39377e1c0869c9bbb0e0c34e4ddb979a05426eccbd507b9375e0c686949bab05fc3494dd382f21a4a6e8cbc900c5373e0ba86929b9b05ec3494dcb82fa1a4a6e4c3a10d3d371e1d2869e9b8b0e8c34f4dc3978a124a6e0c3a90d3d36fe2fa869c9b7b17dc34e4dbb8bf21a726dccbd90cf936de14a86989b6b0a3434c4db38c8a1a826d8c6490d4136be5ed867e9b5b19043504dab8a261a5a6d4c5ef0d39369e32586a09b4b191c3504da38c861a826d0c3e50d41367e10386969b3b2f0c2304d9b8a2a1a5a6ccc50f0d2d3586285869697e32f6c2104c2b98562fc441588231042040c3484bf197e21a443fe88011ac21f9c05187e89b2f069c6cac2250411364e34b850d0e4e14426c8c1770d25363e350866709ea34d26c6c0b301622ee25ffc69502c604dc5ff4d8b8456011c0764d89914a13a44534d87856631b41734d8586da2ee26c1cbdb0841302e34a84e118152e8634a8c59174213945df4d81963a2ef26bfc3a70d3d35766ae87909937326c5594d7d99362ac25f8cbf1102d2f865f087bc9a9f353c3e64b1f80762c7c13b4d1383e607c45de82471a2609f26bdc0870456078a6bcc1d30dca075a6bbc9b9054226ea6a6cbc3058235326bac8f30a0223d26b9ca090b42282a6b8cb11177935be13a8b5904ed35b64978bfb125935ae47f890111e623d447386fb11bd35a619086d70655359e34880cf0daa03326b2c5290a15358e23f850a971b0f4c31c869897eb09f43608278989b313434880ad181d2fae34d8c6d0d360acc19882e497f31a74125840106fd2fde34880d70d82034a5fdcbfb046214b434a4bfb84521a5a611c695094a33aa612cc7519dd2f7e148869897db2f042234c75825a31d43494bfd86160c1c3554be58b7a340a6afcd5f17ca2ff45f68c2d10a22f7c6128c2317f62fdc5fc8beb1062208441987e70ffa2fd43f388210f7202ec3484bf58f821f545fa87e71042036c3e44bf58fc61f443f087f7100e2fd440c4c2398461fc43fe8804984b1ff4612880710362fec4194be59aa621ea6afc88f111a357c43e8be510fd357e616884d186a30f45f9cd5310f130b66168bf317e2206c6af8c2510112fce4178bf1102a203441688230dba20825f8cd5f0ffa20126b0cc210fd9357e6108c230fe530866108d5f1ac22fc45f98d5d171935865f087be9abf353c3e74d5d8f1a34343c74d5b92762f4449e4d5992ea2f3c4bb4d31946e0d7c51a4d579aae34c434e8a850c5e2a1a6abc693150a0f0c5434d31950a33b45434c9b99362abc6938aac99371a7464d8aaf1a622ab264dcc9b0d4130765678bd915a1355656b8bdb15b1309661187f7184a353c5fc87d29847308c6aa8be1183935566a787d097c31ee434880790f75354e4378d5310de2f8434b84b910e1354e349887102c21a7a6a8c0710d21353e3e480890f95353603780689a971a6c15a823f05c935265e58bbc9a8f096411c4d458d4215fc6914d43893a136a6a0cbc7048208e269fca6d071e29ba69ec69d0bea1cc42fb4ba18d2a33ac5d084d89a770ac41538bbc9a7333ec69bc07f177934d635086410e6a1922606c2c7181934ce34f83cb075134c61f98d2f9a4e1a72696c3e70d4134ae34c8c49177a010c63e4b5785f22d5c17f4d2980920a325f7cbef09721a5a693c65707ee1a82689c1ef03e207d45de82a31a261aaa692c1a903562ee2690c27d17c61a741c2837f16be3482691c6530bb6192a690cb451779347e28f82170d252d565aa8bbc9a3b0eb41dc86aa9a371a4c0ab8693024a06440be4d1983e204940eb4d1798ae2ef401c80d89a2b0fec0fa81d29a270eb4152827c9a2306ac0344d0f83e206a408d81d69a1b339402786949a171a741da836b06fd34261c4838b1779341e05280a9177134161b983711771340e62482769a03164434d4cff8be21a7267ec1f103d533ee0f181e9167a33e60f98bbc99ef147c348834300ee033a67ac63719d533ce536862314dd33c62d185a5177d33be0e886c703a933b61db869e99d7135c34a4ce987421a7a673c5c30b961ab2672c05108b61a6264bc40f192d313e62783a098ff163c63f4ce3956a105c55b4c9b955a2abc64d865b0d35338626e871909b5337e34b852709ea144266ecc8b0c81336e1478698995b173c6564cd99156230266bc8f303ee23d2637c4ad18dd33562e685b699a71a5c257851499a3166434d4ccf84061a5a666c6150e66185a665c4b5199312542494cad8a6632b2663c69f073e1c3c1d14cc5873e1a7a661ca9917aa2a6a660c6f9040532fe504830f141532f65368a6f0c4e18a45df4cbb8d9a03c265cc6450e5e192a65bc9dd13e132d651f8bd3148132c655c8cb099670b241904c95992a2b0a658cc95158132be30e861b0d5932b6339867e9957198c33086ac99531a5c10286f71909329e33a86630a5e19fa652c497177d328e1fa81ad07cd3286257852109c6137264fc4e309ce1ab264eca6d071a29ba64dcaad0806)) (q (ReplayFast.packedGroup 6 0x1a6c12483091be93bc60b6816f18193bbe7228ee49ddb35843928e0a9dd71a4c1de812b1dd6057c6c84eeb8d260ef409582411dc23642774c1f102663b02773c4bd09762eea772ceb90d2a3b8e25f8dc89dc305645dc4edf8d3a1ab4657862b1b7d3b761aa80a106593b6e11182089db3133c2668d3c9daf12dc25a8bba9c630b2c0538e309dab047c0a98dfc9da709dc380827a9da307cc03f81e6999312d46644ecf87663ae275dc5dd1d752c6e10c86aa962f2c5c58d8de49d9b103c20b8dac9d972ee46928e3e9d93187c3108bbe9c77119c71d4ec78caa368a762c693032a00ec7124ec38d9637c2760c1eb0da607b275fc3f51a4f349c6d14ebd81563a8a75dc53b1c793ae66e486ef1b8136161b58d849d6f087c11686aa9d6b148c28c8c8e9d6708fc7014ca399461a8270ec6a1081e38740dd81b917713ac61218e029d5f04dc6fe4ead8d260f040958dcf0dd63642755c191032a2ef2754c0771c293a9e05a8355065938c6042806b1c61349e69384030d393a962ed8c4f07661a72751c03302d2378a750c4771b393a7e2f185e517753a762a28e129d3716f41a2869a9d33285450b8cbf13fa277c4f44e978d2e12bc28d8daa9d2b1a5c25e84831ac134ce1d9869f06ca34ca749ce5513fd3a464f289fe9cbf27944fc4c9b937e2752724cd6d1351392e4c989a89ab3264c4d74d5b9ab63562727c8f91219394647c8912987f233c4714c3b919e23a2613cc2711813106441889c9aa7354c44b4e579106225a72dce591cb6283a72cce551cb227ea72ace551cae279a72ace531caa275a729cc051ca62702602cd6d180a26aa6b6cd6d188230ec61f895e9adb35b44ca4c419c9a310472889249c9b3934727890e9c9b357472688fa9abb357472588e49abb357472488d09abb309c6ae88c2984f30bc61388ac985f354c61788989aa730dc6a98884983b2f04024802c9aaf1a5c25e852908f6142a665cbc50bca13e46654d4f8cf21702616cc2d1022353c6ab8828986f30b461b8c1d102534c66988c9a9987330c72f4e8f9a62397a746ca6b14f13a2e5348a789d1329ac53b4e8794d229da742ca5114bd3a0e5288a5c9d03289c60d4e7f940e286a73eca05143539ee5038a189cf3281450c4e7793ba27ca73ac9b5139539ce4db89ca9ce326dc4e64e6f9852267a600c919180139b648d8c009cd723c44814e6991de240a733c8f11209399646488da9abf357c45c4c219abe22da616cc2d18421fba616c7eb1005311e5638c4698572b146234c35958e2b2a61ecac51595398e73188a097e7398c44f4d5f9cc6357c4514c399872221a731ce6317e630f461a8c2b185a213a731cc391115398661c8888988f2b246234c959576325264dcaab1935397e5548c9a9afb2a9c6be4e5d954a35f2661ca83198534c65408cc2983329fc60c4be794fa2f9a60dca3318352f865188be0996b28bc65a8d31147132d665a8a429cb727dc72cc9e31caf274c72ac9bd1ca7269c602cd6d132130a64b28c289863258c6184c3392c230ca6acc95d187535b661f8d6d1ab2256c602896a9ab335644bc4d6d93062612600c92b180131164948c449887249c6214d5b9246310261fce51187e356c4908d6d1261356e6ad893e9ca3242c727c8f71c9b2384725c8cd1c9322fc6aec8a9184f2254617cd53110130de4138d4e9aa7355c6a98c37185e211c4128c269aa7354c4394d57901e30763f587fe983f1dfc60f4d558efa307a623cc471aaa307456a4d559aaa2b72623cc471aae30745694d579aaa2b6a661ccc3152e355c5464cc399862a8260ccc19152a355c5454c1999862a7a5f3cbe71526355c5444be799862a7260dcc1b1a6228f260dccb5148d2f865f08d3114752f8665a8a44985330a45f08c0512e52f866ac89809853260c4c64c31986230a46028970985335644bf4c319306262a619cc33186230144b74c319ab225f2619c983131130ee61d8c33180a25b2619cd5912f530ee4c189869803300461d8d6d127130ee6ad8946988b311461d8d6d126d30ee6ad89449887310c61d8d6d126930ee6ad89429883310461d8d6d126530ee6ad8940987330e461d8c2b109630ca61ccd5310ed353e6a78c39186230a44244d4f9aa621d260fcc1f1a9e2f8460d8be718323572723c03f0d2139161b785e10d39390e5478b8d15213906516833b14552d565e3827d17c62d5411c4d11978602046884e3f978a058c09b81169c7b2f1c2aa85470a6d38ee5e1846308c1350e34a84e11a8538e65e1806b00d1358e34b85291ac5351e5e38d469c6f2f0c04d808100d133d634b86771ac5339602386950092339467a869897b32f6410e841a9c6b02d40d9822502da0822664cbc5199138ce5e1808500d138c65e18d109a47348c3504cfd826633f2656cbc300da0ae40344bdb97b632b2637cc6f0d2930561b28c14994f2f6c6534c5b978a316a635cbc518d538be1cf869e9c5b0f345ed8357084138ae18186cf05f938a619b8bd90772106a713c69d16b22d7c1c04e258d2605e436f817a997732ec07a4c9999321a62650cca10d29323e64786969c472f2c04c4e2189b21a5270fc4df0d2938761f186a097a32f4429a4e1b89b61a5270cc4dd0d29385e26886929c2b0b7434d4e13978e14da5eacbd50c7538462f9869c97af2f5c3384e0f8ac61a62706cbd90835) (q (ReplayFast.packedGroup 6 0x26e2817c9b90e0e26ea816c697095e14946d5502b8d2e36647048bfb0e5607a2814c1030d21409e5ae8bbca04b239c47e4c378d221ff461b5023806e06540c04f1f98ae3c7a67cc1f119f1408634e849719fd405e0b78af10066405a80fc03304e9407634b86771776324c2408d609e830ec47a0501b8d322f7c3818cda9d63096415a8eb0a033199469150179772341c6f15015823e0602809c21b041a32066408696a02309e437f82769f7731947dd500f8766340a689c3b31a252c6658c8b1d1bd937be0418deea01b026c04e8bb89fb70e545de86271fb5402e1a086aa963f35bc58f8bbca0133e6c52c50078d2605647f15005848a2ef27fbc6531fed400e37f8df6a003120c2408bba9fff03b436a80ee9fd71a5c2418fea9ffb2e341e586650c313fee17f870305f93fe634d8df50d9237e27fbc69b068601dc6fb4feb96f62ddc7f586969fd33fa434e4ff58c321c8c30a4ff3808632ea7f8c69d0ca6176c7f44fef80f21a427f1c693077a3f8a74ace950d2d344e76980391a253fb666d8c7b171a300c3094feb8a363b5c7044fe99c221c846dd4fe789ea199c3264fe597920c4c5de4fe3807a36427f0c11b03e233ba7efc4af0d253f7601c8f709fb72f245df4fd98d3614ec3298cd09faf1a741258d209fab15247094fd38caa19327e8c691021a08446f64fcf890a3ee47e44dfb8d2e37ec6d584f51f9b07ac36681e69f970d0c77d4fc98d2200e41a18de49f4b0d0c7d24fc78436073a7dfcbfb0a4a3efa7e2c51f1bda00e43484fc3895e32027e0c03917792c5e2428b169f6f3edc34b4fbf810e078a74ac5251d293ef62ed8fbb8cca19327dcc0fd0d213ede2928e969f6b120c63f4fb39f5a2c445ab8bbc9f63268c4e2898f1c953ebe3338dac9f5b03ec03e80f29f5737a45948de698ab1a840db8c549f530acc05683511ea53e9e45288a7034606945de4d4b86ba021c17c4ec3856a08fc7618d4a9f4b092c1d98274968336445a08dd29687073c5a181d29f47091413e4fa181fe04043554ef58a523bd2656c08519593e7e34e83b317f132463508667192130de7aa8c369bf72fec29281ea9d0b1a6c7428dfa9f031a6c03b8f8108023a163848e149d0332ec18c8f70990311fc6404f11979a2efa721ce431e2134c67218d309c8339047404be79c862f9a65ace41196939866aa8e609ab73c5c6ad4d6d9aaa3c5c60f8d6d135d30ce78b8c3298633c5c6184e6f9e2e39ba5f9cd5517e530e66aa8c389cc735547314e55983e3c5c6aa8e5513f130166aa8f17183e3012724cc1f1aaa3c5c7244d5d9aaa307c6ae4e59983e3c5c6aa8e589ca7307c6aa8f171ca627526a9cc1f1aaa354a726cd55183e3932613cd55183e309a617cd55183e30ba61bcd55183e30da616cd55183e30b2732cc211cc93a4e6aa8f17183e3a4a747ce431d1d330e7218cc29833390c60c4f619ec23a12741cf611d052f867208be0983739045148c1a9f3b3d845264f9b9ec2293a6b2cd650d2d3e665f7869302b61a7a7cbc16d02de2ee27caccd711fd3e4e2c1858517753e463338f458ca63d12644c0a101e5375e6eb86ef19113ab6349803d04263ab27c7c69f07a205a46624f8d8d220ce47c5c0331bd13e260198ed29f0f1a6422c86371c1d3e1618883150d553e0e14f803904f53e0634d8077080237ea7bfc6a109ea19a46d64f358d36278465f8f34999b3b242ed8ccc9efb31d424c81d699bf1a5c27a869719be149c392850a9ef7176c7648dbc9ef333cc5394d9f8d2e089404f8d9e9eef09dc7bac29b053a1aaa7b9c07700f234027b8c6911bce1b1c6f24f6f889611245f64f6d80e207cc0eb4f6b825600f41e081809ed31a5c6cc8dab08f6324a7b3cd7713853cf67218a671e7a3a346618c191abf325472e8cb11ebd323619c8c8d06493d7603b86909ecb1a74329853b19fd30866aa8c211eca22447b18f5d1abd3d965f98d5e9ec73cb443e4f618d3e29247228a4a9aab210c63a88449c87390c34f4c1f983e391c6aa4f5f959a311a7aecc391cc53d6e6c4887e9eb31a4c01883b5025636427abc33f068e1aaa715c257061238aa7aac823020620825d1cba30c2d3d4e19a832c9ea311e423e8bba9e9f01247a6c0311bc53d2e01780411bc532a634b8165044e32a2676cced0d392e8e5d186129e93122c24486ac9e8f0d446b44f458bb636ca7a1c06d1c6d3d061d586aa9e7f13845df4f3d94e629d464e8a6114c53cee29c8e129e7322940cf88a69e6f36244498e569e6b27a4799c9fd142130b63fe8c2c9e63270c797c99713593cb64528199114d3cae504831714153ca652b8a629e4f021c0764f259196234a700c3f107d133c65048cf114152e6e5cd8b971c013c8e0958ddc973333445cc8d009e4306cc0da8bb89e3f01ec7114f1d9b862eea78dc22701d93c665008a149e2f255c60b89589e2b376c5de4f1394ca29ca788ce8f1832325472e8c3d196230aa787c4ad09622eea786c8d311cd3ae675c869e990b1a5c64286ed1b3d3c2e34f83b519d13c1e783869e9e1311b46ce4f0782ca0f446624d2f880a34ba782c5710ade1ab2781c51b19a53c0605380ab1771305e60b824d0d353bfe5c683d11c1d3bf629e8e3c9df70ef401e82749df3079c37381e89def2eec7738bec9deb146c25785169a4f0fbc6934dd58d26374c3708dd49de7) (ReplayFast.packedGroup 6 0x448e84689daa0870c8c36c832aa0ef41dc8214dfd824237f2890c221020a416a88fc1311bf9357e1aa8cb29ca70ce477d4c05a22242348728c051936444c7294cc399c6330c6af511d9a5e446c74250b1a162446e32980770d3539467288c42a2332fa467550538d42195482950b3824642ca85fd0bf0afe37c2813cda50e72424a597cb2f163a409a88bc1191bf94456350857f20ad444e4d1902f134935ae4768d6a9a4f0fbc3508d2f1a4e1cec6d24eaf82423aba888c8bb035e22f26efc69f077a3ae27cac8df11d63e526f0cde10dca377a887ccf91af144362098bf0a1df0ce48774f698a523da2700c40f1c012e8e26984d51745442e8048a64a21315542ab8bbaa03f0d0c80f51078d3a187c6dd50ff868643fa770c15f1dc144167278d5aa01f2ef401c900ea2073dd435583c51b6d44065de8c4921ff00e413f50fd99f22ef403a81d6a1f71a7430f8fe8a1f30c043698302a1ef1a5c11280b5190943d6112815b041e027c10450f38256084c7b650d186864342878c35901420c92877c35921db028419450eb8d3e0da476750e9824638fa873ccf903d930de61b90e58fce40f43f450e388b2174c2b550e19f3a26c286fcfa119753c8e34e83b51e45437629586351b5d38061b482c91c01436e03b8690a1b30ef46e250d79fde01dc70250d598ea04ac67f50d382c605a462f50d18d36092c7c05077865e41da788c3130b463c426a5c25d082a352a69dc9b91a7626ea867c0871e2d396e62188fd1221417e4dc905f1375307e15a8bb8966b2cd40f14f1785f21c2417d4d5598da38ac17f807d177932d67318cb51aaa3c5c60f8e5b1441310e7318c429ab7398c6ad4c459cc63112736ce631cd930067318c00980b398c6024e499cc63922729ce631ca5433615982f905fa0d4c5fe50cb8d362ef463682451be143266978da69e233c445de50c787661a7a862c2b52187094470150c18166011c6f150bf8576160434d50bd8d2e12ec6b150bb86620acc19650b987a2331a639c6a10afe31ca85bc6a10cee161c6d650b583620b3c0418e389e4b35cc4fa4d7591fe35ac6ba8f24a16710040e750b19a5e19540e74e459c8a1a7a820c69508a24102857c69f077a056c6e450ad937215cc4dd4da9877e0ecc6d44f038aae115c7074fb789d61a5c2928fb70e3e3c0a855c531094a13fa7dec6531f7942a628c851d0d59429e22884e51c41429674d8efa9deb19dc2778ef4a14701c406c50a18186031c13a509f83e2075284ecb451bc13c7e0388f1ea13719dc7f3509983ea07bc355509780f62c9a84ac1f1026a3f325efc6991b6e1b145ef500b8692402a849c2cd1b593b0676081f11a714246043835505f1398e48f8fed12393d867b08e63211e226a731ce631165423e45288a711261bcc448508d93a20b344e74fdb94da3f6c537508b9d3e3c72844cda91dc71cdc67f4f999f323b8c34b5087841602d40ad8d96a10b34bc3298df6a10701dc10981cf21031bd40e6507f8766090413a4f4f82be3d3a592c47708f62eea595c19703261aaa594cb2916562c947114b1186aa2c4283ec33104962f8a796c87f18821a4c45788b11e5a224472b4c878c222982660c697015a083c34b8cc1190d41ee34a845920e92cb659690799422284c6b989f51cbd41de19b86aa999f1a5c10680ad199d41d634a8531184541ce0568c8ca0e3075436581d69ccf15fc7334c338d2e02d46544dbf8d3637c43658df49ccf194c7cd4e6b9cd6399c47988f511d61bec46f4bad99fe2eb46df4afb95ea2bec606825906a20be27cdc6a11b461cb46d34f779a3a3dda6b8cc0d06aa2d5c6b84c1b98363e6a741cc1b1d05310e6218c3297e72fcc4594f619cc622d27cdcf9b1ec141be7cd8a5a985332d45068a20986330c478b8c29134141b6618899c9f3b30c44cd4cb5996a3e725f0ca2517c1411e05b9046971f391c5c74fed84361a4263ecc7d1fd941ae5dc8d851d613dee7bd869c9db7083405681651db53aa634d84011d513fde6978ff69ed7084c7b54f4f813a3d3a834c35106513d167a286a09f233e443504efd8bba3bf2833c3b30d3d419678186969dcb3b9434f506389da11947504eb59d6a1a5a830c6a10ca6176c3214ecf9d9e1a7a629cc530d3940d60239034a0bf15b469d85731e213f6e1cb8fda9a8f0dac15a82431a8d375e6eb86949c6706d405b82cb1c6535061b382c704b63502776ceed0d2d3aee2be8eba9a6734cc34f4c419cc2310282ec2b50609416e03d80f2a0b319946d350578cb2369282ac6691b49414e2778da29b431a846828da0a0a3194c350504f82561a4a826c3b31b91412e5118be0a09311646754de59c8e3792823c0b9177141162bc86a0a0873dd413e504189ca386a628c22518a140fe1ac832ca07b02bc3484c2781e61b0c07a4e419c823a0a81ac09d02aa3d32818d031206a1aaa617cc2f184e33647968890964f03cc36280f6964b2c9459381d2a0771a440388bf6a0732844596cf9d143e32d2598c697160a2bf46cc8e0917f61cac03d8cfa9ef33de46b04b2b96562cc40e94b2996522cb40e94f3f89ca3cfa7bcc4f309e22eea78fcb0516062bf467c8f1e9ebf1a745298a5714ce3a347478c951ebe32c472e8f79183136e632e8db89a3f1a5c68f90379b321cac704503593720abc4dd50338a76384a818c9bb0556)))) (q (q (ReplayFast.packedGroup 6 0x7c48ea50f18cee43c28eac1f3201d3dbe7b78bbea3a7042c7e3c10f1779415e35084ef20ad42068408fc6a0331a842bc90189b53031c5a14ee39dc636a28e8cf0106720cb28dfc169237d473e79b8f6322ed4736026822b2391306653d8c18a39701c48c94e39836238e25fbd1390d212d6653d8e42965301c45944bad8a322eb476f50d982ae4362621cfed1bd14096469902518853cde62091771e6e449269bcb071a6d3f566328fd4a12f03ec84b51bd83e246f25a9cb5316b22f7a590c691201a2ee471c8b211686315c5fb51c986ba453a8e3c3d11f1e46fc66251c599fa34e469bcb5b1a6d470e02291c1853e406a8dfc163177146f60948ceea377012c75e51b986a20cb28d9c4ef0a3646ca8dbc57f059a3d1a8dacda50e76368a82dc0fb20b53ece050822b010e0d547d951b39c121c746d551b18d42176c6c74c4591fa31128cccf9d2331311e4fe8999188d46be350867722292e365c6869ea35b00fc8a851ab938e448a7f1c69304263f8a821c339208545f634c89a51aee45f28d4c35501420c9a8d3c36b1b91311e4d691629f373a7c7cd514b87fa452a64acc95188d469603e80f49f0f1a642a585d31f0d335623f8cd4a34728445f051618d2a14a48b04cc18d2e056c66051a1a0da26c2712c0371c49467e5098be0a33b06b41b98d0518be463271bc1bb1c6d308e61186949e3b3b9c78e4c2b8ca6426a64bc3f5056e325a611cee71776115c2928c22987b30f4615519b985a395a8ccc9b1232f271c893517b87ea01dc0e94b2d9d222cb284dc5db213537460218dd09877232c4698c3b22f5362e5018a149e7b3a4472f8a1118522f8479e4c2786aa021c6134d8d9b1a362a73bc8cb1aba335c8825171a1320aa48b84c31960a01ec67d4cb386a232ca80bcaf515e6405a736ce6d186130066008c309cdf39b47374c35980239ba64acc95186930f664a8c3ca247448c73b5195a24627ba893d12313d92fce5f991269ec33d848934c45922e3112892c8b122492f9634d8bcb17ca2e62881d1030d31361e19a8d86a3273fb40694c9b99361a5a898c5dd22613a762bb8e9ca1eb06dc87a5027a04e1a82700c1ad1c013c0e78186989deb11fc77a50b9a1721a7a733ce670d413b0e761869a9db7069c76d4c1d813a307285ac09b2169431611d90c49f6f3edc34b4b8f98ea2e3a664c4f10bbe128c6644cb5996a3cd28c8c3910726315a644cfa119113fce07e8ff2a31f2fec076518d80d638da8c5c06f1a21462603a8e22a2b7456c5364daf8cd636ba8c3cbfb044a35828c2cbe91f7d45c68b88cf89f7b324c7de518398ea073a721ca610d3a294c6798e429e273a1c78951338a6644ca6adccd9187545862298cea9e673ccc5f04dcd9b961afc6e64f2d9e5a4492894c9c522513cf652b906f1e793cc679891609d5f054c7574e4f9c9e356a6a4ca6d14de32f41cb83951a9143b61aa90ec9987021c1158ffe9d1b299479e8e8d14ae29546798cc2a30341bc5324e4f9962393a7afc98f0d3226946bb9148a15b26e44dd90ad1ebd45fe2a38f869f6344a48178fb0a2fb26b48ba517b99ae23f28bcc915188945de4579124a2eb270c894517396322ef28b8c2a3213145be72b8cd89b0f01dc6c3516d8dea07928b5c1a9026e35ea8add15b14dd37be6c68deea2d3336446a4b579df22d5c67c51678a524122658ccd9187d3c465048a0b1e563c426becd7d196145964cc89ac9e2316947885119a232079a8b1c9c322c344a44f44b6783ba077c17c4b6396c62d9c6e54f679ece44a26c8c0351b2134de18182ff04a634da621c9111885330e5398c191985457e0438d8a9c0709647014e4d9c9a356a8aecbe11c873a1c8048f139e26390a8adc395072e2ef28acca6d0c4629ba7dfcbfb0a4a3efc37a808703c9455e0508c8ca14f429c34a4cb593d627f483c8cb51421455603e8c269d47011c04e8ea2a2a72c945dd915188aa2fb260ec0331839453e0438ffea29b00cc6f14d179686345a6cbc09f041a365a831c46d20c5326e2948d650e523662724ce491aee326a8a5c33d1c1945267258c9aa28f0ce413a514598c2339a6d7c52b1b5d450e34b84f5205945067748d38a27f19846d3513d80fa041c1888e2297472e8c79f513b93723c144dd4f3b8a863cea89cc2c906723b726e1c4f7093e370a6f0cde10d3944ae0f9912a9eb722447ad86949e63269434c898f1aee3cc27adcd531eb544de22b8bec9d3b14ec74e51359e562ef4888ca090626282a7dec5791f793d6e66c8f5b22213d9e4d28699133226b47b351338baa36ba673cce70b6d3f965048a0b1e563f9467851178262445a883c69d0a7e441a898c53b0a8e384a897c417081e348a896c417081a369a895c07b03d9376e09a8dda9adb392464d4f5f8ada2efa65accbf13bd397672e8cb0985f0f347ba50e59a5e194c6ff5111a2224394617508da11a44448728cb499c7338c7af4f3d99c63cf2721cce31c85326e8468c9a9cc744448728e631ad939de8468e76996f423465b4e55a11a43948888e631ca9392687291111c91357687291111ab93966846911121ca398c72c4d53a1ca354a726d0e522223932616d0e5185933668888cd89ccb44447324c21a222308446488dc9d27423488890e51cc63a4a64acce3192932c66718cb0a25342344ec5127a222231a892d1111189) (ReplayFast.packedGroup 6 0x1a628e3d1c70d31387670e869ea36746cc34b50d9a1b21a7a8e1d1c30d31469e8d3869e9b5f18d46d751f7a3ee1a5a65cccb90d4138de1628e369e2b12ec78a4e5180e63942874c36d21d140de81b8696a31b06ac8c650638af6418a82cd0590d4133765bd8b810d42199466e5211960e2c0c7d3520f8d3609141848dbea41b471434c520b8456481a766c67718fe3b3288ac417081e4452595c41308122caa87ccc6d21f148266db8b131b69481e0438b10a21b44345fe51b5a36a1a828fed1fd0d352cd62ed9058966f2cdc59a52058d363d748fc4c85990a1a82901d07917c136f66de869aa3ff47fc34d4f5b9eb645ba67fd1b50d41460e60b82d7230633fa900d0c71d7147fe1fa81ad0d3601dc70a8df716862d6c5944f699ed21a5a685c69d08021a741218d0a96bb391c13b4fa38d3609147d18b5d1b7d47f611f8e14a3f700fc7b851f98d360fd415f8e14a3ef36643948d60a3eb01d41868df6a0ab41543504f7f835e13bc68c4f8d9e023e345dc51cfa39e3cb282ad0550e723dfa8f9ce9f0d4133363298ccc9b771a7c0b183731c5d2e9e166857f1b7d38de0368e36a1971a6c1a18039219540868108ba71b7547c665f8a14a3df125463551ed9a5e0fd46d84ced8c5e33b26e4c69f077e37228f5c15b097e1a5a7cccf991b9145be44886950d2621f46c4916ea1c718dc87151e982020d3c07951e78bb61a728efccf9177a33bc59c8fcc9e2b13e462d4e978d2e13bc74b4b57810e3be27e4cc571f913f4e2778fd2a00b4254695517183e207cc8b882a5055a2ef26a8cbbd189209545ef4df59d361a6c63690031bea35448024e259c4a2ef28e2cc65177631fc71e51a581f6469271fc03f1acd45ae34b8ee71ac52fde5fd8d689e3b128478e5069842633e4594812519dd342e34e812b1a153c1e6578db98c5a36e25ffc69507a201345ff4df98d2201cc19f810b1bd9400e34d90031bf1473e73086951126226c8e74d7591a63e544768d749ad32fa425281e29d973fb40d781fb1c113946186807d01f6388a6edcd09177a33e46ed4ccd8d4219dc2bf8da2973f1a745c28621173e33326aec69f02ae0f1c1d78dc4973f2e7c70851d79c62478a8aac0fb22a93ce62e984690b3537366e686929b6739141b48db2a18343045dc4d53901a3d546a951e39b0a478a70bc693095e327c70b4fa7914a229c7d386931b121a5479c91d6987704cc6bd4faf8d4213d47d74c8589ea36b285bc6a10cca42da7acc69304263d62790c697044a3c846424d9f8d2e08340d38d9e9cef1ff4348880d1eaa39da6dcc5bb1b71336661b8e61113645dc72b8cd91876232c6ae8cd71ca147867cb8d96a38f0d746044b678d42194c5b34deb80d637aa766cc931d9947668ec86909c3b05946e251d9a3b23874718836b237e1c3c1e88dc4a3b347647018e31238d476e8de8b28a2970ec410c914a96cf3a7c6d151e58d4231948f24cc5824633ba8ddcf5f1cbd427684e8dfe996702746f14ca58d3a14fc87d4e1d9c3a47343484e1d9c3a1a846528e450d3a194c65991bb0afe368c27d84f90d220ce41a891d91f063314659869d1c3a1a842bf8cf9010e2d9a662d1d907a20a6466251bb8d2202846464ca58d3a38743488ca50d4232cc8ec83d106a20ce48dd91db1c623e0c70191e11d9604dc08d8d69178a15fc830912f09f63b445de8c49198935a63488e3106a235a416391c6998b3e3c13d8ebb2212391c76b8cc49c070b1c70151db86721a8465991db08fe3c1c66f51db8d4241cc8ed8cdf059a41a2652d1d9237606a46928c0d1c0541a681e90689f1f0a647c74e1d9c3a1a42615c57f1855441e65b8e789f370eb414e8bf49c3b38741b883731f3538768ec835105920ce41968e03014e471a7cdc35105924742629cc53177d476e3508cdf23b611ec7cd4f4f9e9e2ee2869cf010645331675d91529f1f094c6db50f197f63ffa5ffc22b17fd32ce3488cb30d420ce48784f37986e3cda840cfed210132ce164869119660dcc1b8835123a1385e8548e16996732cc33b83d11f1e33148698e1d07a2331486991d91c0532ce8ec82c9196602c40598d051c06471a6dec69d1d9236f48838ca49a6f3dd468e827c9f231a84277867718e5476634891d91f220db45a791e09f231a447c88d3723b22fdc34e912f169e45ac8f04bf797ee46dc3504d378d222fdc3508677014232327c8cbf70d4213d48ec8b4f1c8a363c33b86910d4246dc7a38f9105961a748df90b896cf46c4830912f035e3be28eec6a109de43be32c91b4965333e45948bbca3b347648e68690a3b33b3c348869d182e2fdc3508ff10c46176c8ec90190ca643bc0d791dd06a20f4471891bb16ce44bc69b80451c7e31d467f83bf1b8e058c0c38c0d238938fe71f8b569a6f2fdc350869d237638c42ed865306a20f4469b8dc096cf2fdc8db86a09a6f305c1e883bf04de33fc14b8c75169a3b2a5abc351008a012c6068bb9238a2d5c69b8b4d0dce2d9c0c1807f1e2943be87790e90d2238c412091dea3cb199469a50e9835243a28f1cbb91a4a43a28f0ce3123bf46ec5dc50ef97ee4764350869d20c215fc16690ef0d2147763508d8f0bd617a47838b2519bd476e23b8cde9f371a843298f9aa3b32fdc35083d10cee3e3c6628dc106a2058c60682710655415635084f520a9475e0ce8bbca3ab)) (q (ReplayFast.packedGroup 6 0x6a475e8bb9047e36441988c4b035e3bbc761830d06160c1c77285db1dda2fec5e386f50b1e16bc76b8ecb1c121a447ae908107fe47b420b8cf7082e1a5c5fd847f0cee337c6658be9010e079267bcc7f19ee1a5472390cb17da454c0998d0d0d32375c716819b1a6d33de67b827504f637b418e83ad165e04cc0f282eb1d660e6407f910c9c53368c75f91fd22361a427e5c6931f961a4275ed0bd1d7a011c34a4ebd8d2a3af43484dc5848a09ea6c8c1af0d2e19dc7779053059a1a6c0e281c31c2a0d0c3484eef8afe4182772c1bf03823a1285ec6970cee06bc6b184af0d260ef423f8d931fda12fc0d581ad217a3b94198869b1dde3332772cee51b221a7285ec1ad035206ac34b8677035e358c2578693077a11fc6c98fed1aae42f463f84bf1dca3bbc6e2921f1b46105c85b8d2f1c52364434e90610d362c541598b4117722f1c8fe8b51169e45ac7f781bf17c62fac6ce8b631b9602240d090cc96831a4c01a8b41163e374a6c8c693077a36140958d90a1a3434434d4c138a522fec6094f798a4a3de2771cb05160e1a64624825507962f7a829c6a10bb6414a676cced1dc540fe6258331207d43de697840107e21a6c2bf8cfe989b1a5422784e518b136060d68cee9f573eac6c08ed2a32346447d052178d26055c7f14b9398ca42da787c2b71b452d9e350858316cd3e661e383cf0d5537f65dc8d851bf9439e04390e69bd30ef401e8d6e9c0b38147f78de8a043022423781e6a44b11242268bec9847161c2e38c230d3e48942ab85b70cee1a5c8108695016a32a2810c5c7244a155c2c38c230b6e19dc34b869f0a962dec5bb84570c6e383c2b582a120421a742ed8f99077e0ef43498f0f17da1a447238b93067209ec60b9217041a31327ccc4570aae171c2a58637244a3e642ab85c7244a161c61185b70cee1a5c2588693034e43da7cccb5d06721a42810c4570aae171c2a58637244a161c61185b70cee1a5c34f8bc1076640840b884b11f32469c349836d208e3c82810cb5d06721a42611c5a91845485e34e8fef00ee446c86b92172041308e6118b911c8a176c34e8df508ae3b3c34a4c23a44a155c5c8869f1d36161c6118b8d0c6e1a5481b8e1d1e360ecc5f6869d1c8e1a4405691390d22416488d9228a06f308c31b8695244a155c5c8869f16f22ddc5bd8697206e419c86e845522a6391c68f869120aa36ea86ecc230c6e419c34a9037244a155c5c8869f21ba34345f68e471a3e1a4482a8dbaa1bb308c31b869504564372833c695206e2e448338df51a1a11547e9503797221a746fa8d0d08aa021c81b4c239846333c6868455010e40da86ec355229e1a42667cc23199e1a5c912855717221a7c74d854b0b8e2fb46fa8e0f16ba391c34e83bd1a3e1a4c8ec8dba9847333c34b92250aae2e4434f8b7916ee3a6c2a585c70cca2f045bd86951846115c7818ef721ba37d42b58b5d0542391c34e8ba9077e0ef413d8693182e35345d784cd175935363488c8f19022fec29083590142021c0798ff31a9a1a6c7838ff0999f48942ab8b910d3e3a6c2a585c7199e155c5c8869f244a3a6c2a585c702ca3c6c5f68e0f0ad62d7472382a12172489a667c69508ae3c0c5f6856b16ba0a8472383b3244f0efc1de827b0d3a1a4c2e38557244a3a6c2a59227199e152c0ad816502e21a4c34a8bed0c6e1124723856b0d220a84056827b1da609dc60b869d077e08346de8c0e999f305c0d38ccf0d2140fe05a903e97231a7c5c88697244a171c2a58e9b1dfe19942c38c2b215e487c87b4c2b96ee2dec3498f0f0d2a12dc6194effa44e1a7a5c8c5570d3e12dc34983bd097a1a540ab8b910a96171c77f8dc49a9b0284122823f1a4a35348738bb90262315a68fc6971d36347c6158d6721b61a6a6ddc69d0b0e176c33286971782171c2a58e9b0aae3bfc3488dbb197234bc34d8077056638c48fe8ff7237e2ee4183830b05de0bc46e28e2f166e0eb41dc8eb69b771a6c03b8dbb23f2317c1fa823f1bee0ba48e850558d3a44e480c4b158d360acc8fa4df5a44a155c5f68e470d3e3a6c2a585c717820ecc83f8b5d0c6e1a548eb8690a06f08ac34883551ffd3f4e2c38bc10d3e1a5433285db1fa6161c2ed86650d2a2f04912869f206e08ac0438e9b1a5e194c34d8355056603bc75c921f1dd237d458e8b149fa7369c75c919d0d212c5658a8276a06f1a5c74d86650b0e40dc27a8fed1fa643ac6d68e451d9d3f4e34e85db1fa630ac82a909b0d3634bc7d192051eba48aa7d1c69b057e3fb475c8fa3243e0dcc1b88b20a45709cc6b3516da2da078a5aece0f0ad62fb41508b5ca43f06bc90f4f1b9a1a115c22a86951d4e02d418d82f51e3548a61068de8999f333c10684b717da11246268dbd9fde01dc88d92171b79489e2ab8e450bb63a9434e816502e20ecc34a8dc108ae18dc781828517da1a4401f8ed2a44b120c6cf8690a44732fc508522185663d4a90fc3e11b59462603f9188a43b3fb40fe8c8e994f18cc2eb8ca6a43731fc3504bf186a62fc290cc693024e06446e64f5b986e3d6a5a0c693006a2d0290bc69b17062e2462e85791c0948565dd84531ded42ee1aa90ba97e72fcc4528f61187221fc43e86f1114d484e34883390b7d460e16c91829e3b2de478e4f8d9f1a1a42860d1bf21813f565bf8fd4a3eb47d434d4f8f9f1e) (q (ReplayFast.packedGroup 6 0x3a36746869aa05340a46024deb933235626cad1390d2141e683c9222983f0ae460f4ec79d8e1a828f5cf0119192fbe5f7816b0d2647ac34a4ec58d26055c1de8ec4996b27d465a50ada15a35dc34c51b9a35646e48914de3985a2bf47d88071191e3fb48874c2d977a31248b74cc7986e2d0443f516f867245ba867c25d082a0d748675077845e41da674d197224e46e688989ac9c670d647f94dd9878a37627cbc3b31f2d36ee14c8dba9deb0ecc77a80b51c6646e46744f978532091c13c4e3386721a4277ac35106d60db48238ef51c663e5c6c28cc7009230b46f180c50d21331e77a8e330d2236141b58f971f12405c1418cc69deb3bd410686909deb0dac1b690471dea46e40d38d949deb069c112836b06da411c77a8691019603241048deb1f2d3bd60608690985b021c112804901f13c4e5308f12a11f04d41c351259c622ee26f5c691041a37aa689d1711a2545de34e83651bc130de61b9177224a423c72b516f80723b4a5eac69509ce38645ea51cfa20a3e9c6584ce39ab6335c72d4e8d866a3aa2837d06f1d1a338a7f3c3511602094c87c4e198c02181470c4d5f8ca6357c7f351618d2a12f48b04d2984ba0d746945055973e3e52694c6991a522ee2737c22103f201ec0f44c9b8d2e12f464d4e719cae32c261fc6370a9615aa732ce65187d30066208b9f1cd63e5460051279392449a8cac9c92329448e4e49122a0db41b47384ccfa0da26ca7cecf9d1ce13cb67ce89b297e72fcc46b4c3597e62362610cbf318413d867b088d6973f3d8446c4c419ec2308261bcc371881398661b8e60a3733bc48dc4ced99da1a725c4cb89173d3c2e785869e97272e4c3504f799ef21a5a90acb2524293c765c08f1c98a3021c6284b35966a1a82759ceb30d412e461598b90999b333435050bd9fda42f267bc65319ed2d9e5bf8b669ddf3bbc3504b57882e2d5a8c5c0b12315322e5bd8c8a95f30b2c57c4ea188d613cc7504ed583523b5290fce45243d347e1aa8cc2987f39ac61f4c01a2f2300261fcc3f180135ae6b58d1f186a1a7c349890702b6365a68fcd6b10fe30e47b08d1f186e3cb26b5cd6b1ec230dc7304e6991be335c7344d6b984235ac4658ccf186a242473790550d3e3b6c8e74d6b91ae39ac61a8e6f120e35d461b8e6116823b6c34f4fd3858e3b728e7d1cf1fa623646b588d50d2a421c8b78c2d101a3bd483951cf8d42473c46c8d6b11aa43d461b916e999f415468f8fd30d3d473e76d8b411872421c43e4fd39db63f4c843887ca0ab241c61a8d1f20aa30dc34b88cb09d6473c7db852520ca40f4646515391be335c8a94fd398722d0434990870d3d36ee1238bf4a0ab237c6108cd71cd1347e61088d91cd5437662b80d8a0cf34bc1f88cb8a453102c84c4d918bb636426afc57f1abe0284348518b8582462a665c4a119952ede2908bb69e370ce41924da998ae03046d44b5584822d526cec125177a315c6ce4e1d969633ba81bc6930d3a342c7ac8bb8a0f33a4483c4df5a2721a426fecee11bf92e4619a8edc9e43094c5ad82fa9bdf1a5470c8e1b1a1a304a5e8c2c91f6542a65fd82231dd92ec634d82b3241d2ece8ec869a9f632c1457e820d19f201c40d38d78a0f741ec34a4fd5982e394a645cb8119163f5279ac9f51e69366e6d5871f1b35488e4f0869b1d22488a654c697013e32a28bed17d1f6245d28c4c1f3061a462258ecb13163a32ea725c6a1059234b2894d1752252444c7254bb5835e2fec27e8d38976f2edc5da8bb31762138c8548bd09c1b0ffc10a83331c193e2e3488077068608347c54af995f22bdc6f751af84263462785cd851e153e463508f910e7646ba8d3cc650d4138de71b8d04a053208c81488209ba70d540794e75934a1a646bb8e74a19b03f402180f89b9731fc6484b6381fa367601b80d897d7055c62783b50bb61a725a7d1711af1428e07d90a296a300f41de83391add45ae34b8c9322d536d634c82591b692d0634a88911b12443261fcd7522f12e6e5d28b9b1e7d3ce62cf8f38a2cf459c34a4f5b9eb630fa739ce45082e0f7c65c4f038d32152c31b8f02a1a70cd48694e719ce239cc88989b0a1c7152c871507b8c6e41ea72bcc371cad381e60b8e069b8f1a7c1de8dc6a2ff45fc34c510d913645da7fcc69b17fa3fe27e1cfc30d2d432603b81d322f64322759c5db216d2cbe20091bc9c0b334419d8e049a6f19542ed8d909f57379c6b78faaa2333be488c5089a1121a72716c3432239375e19c907ea43b08846444fdfa07a084c7ef921c99a71a5c2948cd2a2a723ac47f511d8ca64472813c2cd056e409a865cd05192d43e615990f89c8f16ec2dc8c9e9dcb3b9434f4cf79a5e446c70a4ee587a24362761c35b0d55364620b840f1b613b5609b8ed49b8b0a646e24e298d4213e485b4c7183e231c284fc129213d312e59d8180a0071a6c6369002a093412434a52019a5e0fc467f50bd8a363d748594ef38d360acc77950c3847a430a826d04d0d3d41ae03b90b320d5447e08e911e9f97305c125869d1d92176c7084ebd9d7a1a740d58fcb1b0a42f490086949f9706a40d590bd0d2a3f2c57a90c09f9700cc3484ebd835206ac0d68697035e176c75e8bb9199a1a6c11f8fcb1d7a06a462581ab17720cc434b8677035e176c0d68eef1c521a5c23f867719be42f40d686950356) (ReplayFast.packedGroup 6 0x45ba84dcc7f0caa426a71bcea31c6d356e8ba919499d3265c6745169a2d2356a674cccf19d13e4e3508f9323b92f9e1988ea6a33335dc8cc4d7d9afa29ec5f34cfd882e33f469c4c3195fa30c28bbc69d1a1245da6afc5db1abe46c26f4c691007a0ef46f4917304ed312e0928c4a961b2fbc700869c9c9f237c66b8e4e9b573e546ba8fb711952e7e6bb9196a04b335c8124baf99ae396a82fd1490b4a417a5f7c16f0d2e2fbc5d786a10cee2e7c0b4869519021a446d58bfb161a453e1aa914e973f05a434a815f0d26362443e8c39168222440b786970d4219dc5f78baf190220348cd9169120e2e7c8a18f9522f2300446f8aa3161e2c345858bc1035e324c277858d1196335c6588ce3220a41b44cc8ccf23723e5c2f190a1169e35648ca8af10aaa44c471e85470d3627844f48a0323e239fc7fa85e30b1a1a5c33b86911d0244b41a18dc49feb3fd43328f3517c2306c5ac86909feb3fd465c512d98ae040407f9095080e10448968d2f22362d0c6d482191eed2bc65f781690d2a1a845d7816f0d2e42845868b0f15e2304c2d98c8e95e32bd45798af11a522fbc0af81690d2a1a845d7816f0d2e19dc640869322862f04649890709de224443e880d2336362461c8b4122d2232c6718cd711be32c48828f97169e2e7c7ca91791332333c6ac9195180241b48dc8f5f13d6280c73f85e30b1a2a8c9118a6117de057c0b486950d422ebc0b786970cee320434991431782324c48384ef112221f4406919b1b1230e45a091691196338c66b88df196244148508b4f173e3e548bc8999199e35648ca8c0120da46e45858f5f13d6280c73f89a51aee263c551854913ea32d474c8be118361a443fe8a7b20de3d54721908d1f4a277a911ce130a761a6c91191f117c2306c5ac86909feb17b47fa4b5996163e945ac4d59931e35625a7c99922fa263c6ac50a182de1a5c3508bc11f2e1a6464985550b1a2c3c89890bb0d353e5e5e086a102de1a5c6498bef16162c3458781690d2a2ebc33b84ef19023e5c34c869d0766163427c84fb035e1a4474090a107662f0418c8275182e4712850c5e91c7a021c60b80ed04ea2fd4850822f01820d245a74f9786ba1a747cb86970d42324c27781af0d421a5c33b8c8119761a741d9858d0bd23ee43488cf918ae03fc8de83fd07f2419c20b8dfb23922cfc59d822f1f423dd46ec4baf82de1a5c350815f0d2605a45878b0b15ea2bcc5e08af117de2ebc0d78c9309f613e428185051cee310c3508c930b1a178c73b869b0ca632e47f685030a321474329858d0a76178c34883391f1a3dcc2dc8ebb19561a62621c69d0d421a441d98c430d3a0ecc34d86a10b1a1a4428d85190a3a3fb434a8f970bd2427c69790670cc619846f18aff221e451c60b8f730b4e16e46308e13193e18c43078dee9bc73e5c6f1509f9f2e1a4428d8fed0d42427c6f14c438d32451c60b91c4975f05bc0b486950d222c3c5868b0b17822fbc5d78c430d2e1a8433b8d63199a2d9c2f2901d17f60d548a74c438d363d7419a8c42975f1a445d7869916be2c3c5858f5d066a310a655c6950cc632ac65786310c563fa45ea82a11da539de3488f5d066a310a5d7cb0b161e1a445d7869b1eba0cd46214baf97822c2c587815f0d2605bc0b48bef175e2d7c4d189df10fa2c341aa8a7b0d421a5c33b86951ac639dc5c98b7d16fe4074043918e9cef1a5c35086770d2a358c3488cbb01fa15fc67f864f0c6e241c28d88cb18722d044698d8911221ff472b8ce3173e35d48bc8e771332333c4d6912714aa1a74732906d23723d5440685190a3a2a8c4fa8087140203b473f8bfb1ac231a4853848122763c446489175142a237c4f48e8319ae35b479e4baf8d223d7419a8c4296bf277c34d8a550d3a2d7c0b7890702be21f461c869302d22d045cf86970a36232c6ba91791cca234c34a8d8911221ff472b8ce320da1a8433b8bef1ac639dc4cc8ccf23721a445878b0d175e26947b38f07135a27a48ca8a0314f639241d98dc09c93277c4f4869b14aa1a747aa880d0d4219dc5518e4506ca2f646c78a6113ea237c1ae91a51d32335c7f98e4922b641e48ae4baf97de05a434a8b0f161a05bc34b8baf1826057c349869d0c6e429c35086771ac21204483851b119621f461c8b4111a6362444887fd1cae338c5cf8d7522f2358c73b8999199e277c817919713ea2804348835d234a1a6c2bf8a551cca41b48dc8f55101a2a8c5e08c0b1976324467880fd11be28548ad90b919ae398c8ba89e913fa28445f0900914f634cc7894baf8d3a0ecc0b7869702d21a54350867717de358c3488b0d16162f045c98b7d16fe40740438baf17f60a047ff4bd99c8a42da5afc16f02d21a5c34a86a10cee2fbc6b18b0f161a2c2c1ce839b16be1a447ae833518852d7e5af86a10d3615fc34b867720c12d7e350869106721a7434d857f0d2219dc7b88b5f18ae48045ec869d0d2204a46ee8b6523222dac5b68f0aa1731a544fa8c131402429c73f8f11142a3a0a783c999134a3d9c4d689e9232a280c73f8e83142a285c5d6cd7313ea27f25d7c33904ed2d7e34e82471bc22d7c13f4f0b810e03b257bc69f15ee2bcc0ac8f0a9a9b2fec29281e89753146c84052198d260ed490c50f5960a2c0c57e8fed0a362ca43484d298d320f2c6944f2d932e3cb2811c1572045))))) (q (q (q (ReplayFast.packedGroup 6 0x39561df8274a02f012480b50cd813e08948664dd181fa3742735c9f513be1a6c78c8e6b1caa3c426e8c039053e3742757ccf31cf934ae7718d2aa177277c6748f2f215b277c34d8f191cd642b46784bdf879609745ef4bad9b162eb485d4f57984631927fcc0771ff20fec7ab50ef8d4215fc877511f9b0a3b8488f511193be44428ddc9df134a263c797916313fa468c8dd919ea383021c34c835d2381338e043835d19c546a65308c46a1b318147f84c95a1322d5a7acca61230346047458e8f1eb232527c7ce7d1cb92f6e3318bda9eb3397473e8c191eb23ca28e0d1c11f1e33ea7cccf9921b1470634c80432381347e6398e7c988f442c73e51119e3239ac8888c469eb333cc52a4c21986a30827b1cf6318692c2e8b48bae98e304cc638916d035e36428ddd11123753c0e34c85c71e0546564d191952247263c797508b934645948454ce199c21a527ebc1391fad45ce6f591729cf739ec7929122a0bf268c34c89df0d36468c8cf8a091e56417c72f517d934645f288acc9d14c23ca264bcd430e32302a6dbc69907920a746db508b931e44a27f5c98f23a936364c7917296fb1a845bc8b7c9ec739847b18cc6983329d460c4e7d94e63062667c999199d3a3e53d8e8e9a6329ec69851aba35639f2891d1231cf932de65b8e7c9cf346ac73c5195a24639e273dd1231cf544a68949194a3ab44a44f55175a2ea27aa704cfed041a382270fcbfb0312387a8f2d1e50d41324664891d4a01f324480751cfa39e1a8289fd13f0d41392e725869695e72bcc6c64dc79dc2371a88ccd4d2231332609a8fbea0071a6c15990029c6f32fc8d14d9593ea32fc78c4da58d4236946d64faf9f5e1a82829c6a10cca176c32985791971369639c8da4a41309749044dcb9b961a82799c9f5197e3cca6d9ccbf1b15450633a91329da32bf45828ed10dce45025f8c3cf17e135c68b681331ae1479664991e49faf10547684ef38d3a0ecc8bb4d519aa21a628fac69b056610048fa8ef3177939564fe8cb122c542368468e5513be32fc61451cf8af24162648c3b3048e0a6413e4e1f9a1a387a5d0cd0d17412df65be84f71921388e1778e229c070dac7014d4b859a15e46a54e038482380a89fc64f227d39c64488e710d29338e78b825319f544464658f2b2222338c8e74daf8ba236ba738c69310fa3624738517da2fa27a2875c417081e34d27d7c5db1f5d2f9e1598be698ab263c6024f9399e64022663ce61198d3e5661a8f949f831a6c039830d1be143fe14f90fea2ab0d548aa50cd86ba021c866503b9ee240ec7e04f578d362ff47ab8df0980f301c5df4f639ec630da850c23b1779434e86990a11f2615d462a86a10cee477262acc5521d61a72693c9df22c538ce0508e329f273e4c86990a118aa161c34d86770d3a13bc693824b06861a7c5ec83b31fae01cc7424f639ec64432856c9fd215a458a7c9c69b0d420afc34d83351db9434e850869f21a6315434e8f9309de19942bc86591b663b3a7c9cc550d3a43ac35050d398aa1a7c869869c9d133a2c8048c9d14c131ce52b8c72a11b3964509908c985328446145009a0123a22639d00914cd42ee5018a169cfb280473e4e6b9402285a620cc411cd530866108e6a9d1f2a8c7474e5d95463972683c6770d4133b61d98cec97e3104c5f84d8d95ea36325ecc36917b13f9e5838fe69e3b2df478e4d9b9b361a5a706c3bb1c1946d665b8e7a98ab44e462a915721421a842bc84ef0cbe19dc8da4c5597221a6a725c47f0a4e3bb2823cc171e0a09ea850d0a1208e41cc3485047a08e392c34d84ef18aa1a7c85081651f220dcc1b883e104461a44683820d04112c3e125901e9c970acc5f390a0a08f1a8420790a1036e088c34f816518aa0dc41b990471c9607241044c55a1421a440568c8d18aa19dc2778b0f0bb642ec34d913918e542ee8508691015a42ea62ad0a10d420b2462a4b0f9d9e1a7290cc2b31ea52fc61168bf0a143428434892190cee455a90cd21921422c3c34891b3096a12dc7c990531b2a38dc34d5053a0a631fc8ab4f939b2a1a44868869c9b2b2c3c8509219236612dc25a8d951f252c3e58786911d5a1a72869c69b066a0acc8748f810486434a734cc211cd1486634891572432021c11590a1199236547f54cc98d3a1a4485084ef1bea3e448684feb8cee13bc7f58cc91a6e1264829858f0b1a422a71bc6910d3e38dc64b52198d22455c90c8691214213bc33b91150d362c2c777511597221a4290cc69f0d261a741da869102ae486488a869f1eb21a4288ac69b222a347c81a91a9059630346c28eaf166635fc0c28dcca35308ac04380a123d2374c3498157243246a47d9833d018e03145958dd4a22b1a44850867709de3e4488a8bd09eb31a7434981571eb243a403b8d0b206e307c8068d10a1431a8489c86909aa71ff46a94b0b8d2642d45854d8d810e0d546c650ed867243b27cbc07f061a3fea8dcc03d078209048a34f0f85863c3a8bec999135a45f26aac2b306aa3552671c8f503ee23ca856cb83170a42b2658cafd15fe34ea587cb0f0d220284646509b931e33a2587cb0f0d221a8433b909b0afe2e4434d509b8d42195427791b4a1173b5c8458be922d92c2e34f8ea316153326664909a961734146ef4b0fa2721a428b9d12913d146c627786a09e4f08ac7934d39853e) (ReplayFast.packedGroup 6 0x6047df8b49082e487c7914d9d83463162589c69d0d222c4c8b750858d221a6c05083552431420e69780a10caa446c329869b04260cd41599083162a42146ce50b5a2721a427a6c15f01563d328afd15f0d421a4485a915f0d4240d468283bd1d7140d681a86909e9702ac7a5515f8d2219dc8af91e70d3615fc6428d2f17d63aac33b911323ce1a6c2bf8c851a5e2fac8978c3b0cee444c7cc869123ce1a6c2bf8c851a5e2fac8978ed11af6084c7d98f5d0672072c6f44eab8d3a46e47554c85a3ce1a6c2bf8f992226457c3488edb0cee35ec64285db225e3f543298d8121a61a44718821302560ed470091e31b0a408c77790c31c4936066c08c75024a43547d98beb16a211fc34d86530bb6384430e8621077a15fc33b912f21a6084c5948ed11792065401b8ec917ca346c5cc8699098618b42dc8ca71d6a3b7a6c0c57f225e1a448698d8103e23d747d94d8199de36040d78eee990b1a44718915f0d3a46e48f14beb835e06b467f4e25835e476a87cc33506960c1c08782a91be534660eb8d19023e31b487c8bb9169a36fa8f3cb910d21444e34891130d3613d433386771af6479c86982130d3601dc19a80a116c637dc63681252105346e10981571a363892889c6770afe444c5f58c84a22744e4348515fa06a1a426bdc69121a6084c166831b063e0b24350867717d63b6c6bd8f4b22be2d4475e8f5d024a2ca45de8d2f222535ee16682c90d4219dc5f58c8505661a6c1638c0d1a4a04dc755912f1af53e663488f99035206ac772869d237200f48604ee59f3206b40d78eb29d571a4486982130d3a3edc09583b523c6408c035910e9f333e647558ee51b92377c84491ff21a63834348833500ee3e647558d5d1dca084c8298fbd057e45ec1fa8ca31c7248a401880ab01b22d847a951ff8d22434c1098335057e47fc85880a70156432a858c33500ee084c5b150899dca3e6475586910d36414c7de90891a5e40d471c4ddf9bbe3e647558691042642c48ce90350d21372634886a11d66161c6118c931dfa394a844c6910d363f542ba812b023e049463a821302ae42246e48e4506e2384478086211c0a31745e48b5117793ef675d867718463ef2858c6a1216234b2755c6910426055c34e8fb702560ed475581811d7200c45ad4f998d22434c109815715fa2c0c5828f6d21e62ca463a811f0d3a34bc69683ed07d63f548448dc90d3a1a4469683711e021a440388213067200f406c810b02123e62702c03d1c093b9677286989a5b1a8433b8e0b9c161a8276acafd160636865828b289c73434c10986a11c7236846828ed49c731a8403582d3014e38e40e981e11a593d7601e8b511a62084c1de8edb02ae06047558f6d035a450e75e86a09f6f2d443484b5b8d221a747188d8498a71a641e891c295f301ac57c4e6b9b2a39aa5f2cbe518a542168428b5b19ed2f6e31a8bdaa05b0ce45dc80331add409e2c386a0a247448c350869b23ce409c6fb4e0b8b0e2cd2891c69b07ea0adc6fb50fb8d3a176c87d4ec3869a3b0a889c6a11b4e368c0d78ded882e199c7684fc79b121a526fcc33f1bf23f1c6f64c858d42199c6424ecd8d42176c63f83351d9a369c77e911ca24f465c893911322452d0e1068e34a3db1a8427a86670afe19dc6d24ea5967a2ce483850398d2240e433b84f50cce3a948f6869100ee3a9c10691e7168547b675291ed1c8a1a7c33b8e0b0d2a13d481684f50cee3a542928fb71dda450c7ae84811fda3a7c725502d8d26176c092869d0d22100403b902d03b22d2c7914ea5a3da19dc70586950a4a13d475284bf03fe358474a848118c93a968f68ea50d3d40b67f68213205947b634886770cce13d48f680771a62366c10681a71685366e70586951a6219dc33384f523da366c2578693024a420a6cdc4f50cee382c34a8e951a6201dc33391ed0a4a366c6fa8c8518fe370c63a9080a1a7434c3484e0b8d22382c026835d1985392e34e84011685382e34884f521a601dc81c85270cee11fc70586671c96479e20091e723d9392e0f881d3039a069c0928e4b0d2540e61598f469c173fb41068e0aa05b40b43494b83970640e2907c69b06860914907911d1e1d3a3634d82431d193d465dd8f5122a132a633b8ca89e9705a47a54e4b8d2e19dc7254e2b856638ac0508fc91aa93f8e25784bf1fc5373e34983bd007a373a5a2cb451c39317e03b821907fe074a869cea721a61a5a76aced518bd3bae3498213007a3baa88ace7d222a30627c8d1651f213fce7f98a6f1a92456c2fe8b86970737344fe4f919aee356a595cd771cf12c460508b109e53442c6148f289a63455c75386971a621a8459584ef1f212cae34d82b316552e1e5c38b8301f6425c65d8bfb174134c61648b2aa177365485d4f8f9d1e3e3a794ce7d1e5234c45388d7d18792cae59590429f773a1c8258e8f22163e3e7c78c3c993734348a74b0d961a3072831c69720c611fc2ba84ef0cee196464d8fba96572cac89c86a096573a9c34b8b2b0cee13bc89c90eea1773cbc4fa90baa0bf417c8d14b2b97221a6a6e6d1651aff35dc8b14f1b86be171c78d4b3386723bc27b2c69d0bc63d92603c1311f993a9e89c8b910d36367c35084ef015a3e446464ef19de23a9a82fd05f14153d267a48c06a17742ec5c28e6aa1bf0f141e6828b0512437a8f4c08723d1)) (q (ReplayFast.packedGroup 6 0x3dba874c69d0d360acc8698077066a173476d8697172a2d5427c84fb221206bc5f88e311c02420c34990e91bee34bc529869d0d3632fc8698077066a27846548edb0d2e2e545aa84f909f6442489c908310fa30e44658f6122a6310448391791cda19dc66b88df1c021a4c6798e0b13ea407c20b84151d9a298425b845517da263c01f8bb11f3a30dc7d391071e1a396c6748d951d063a1c7478c3d1cba39f48858f3322e6393c72b88932026359a80fc69d1a5e2e546548edb0d2e44e42ed8b55035e2fc480f8b1919523b6c8418693172a2c0457f869b07fe0fec03b83350d2e2d5427c84fb221206bc5f88e010b1a31fc76b845517da00fc7e880871df245c40e382771bf2347258cccb916ae1a6c1ff83fb056601dc19a84f909f644240f781c71632324c77e8be3075a3fe280fc69b066a2d540d78ca9176233e480f4df79bee38541858309060e305c8e284b708aa2fb401f91fd17723f845de8fd11a3a340c80882b118cd2c6634d83351c02420c34984b708aa2fb458c803f04ee43e468e501f810e3be2874c69b05660cd46548edb0d2e2e545aa84f909f606bc89c8bc11e963a7c6498c7f21d234bc1fd83ff19723bf46df901f17620c1c1d68eb719f943a634d80771dfa38525aacb9521a632a476d86970cee420c3498e01215244e47188b550afe3bbc67f869d1a5e43a469a8e451d9e1a7269acd3521d642dc6b88ebd237a37b41d98c0d15ea3d2c8164b5597221a6a816d02d177930361d9833921d238c460691d71b0a2d526b8caf30142021c8aa8d70a18743a45798c27181a430c8eb4c278142315c6134ca9972a32a4050835518663b749108d5f0d353b765ca8ca9186613d489c869d0cce3b7416582c7212646fc1d98c4e9dbb0ce476e4f8fa01231cc7c74b95a2721a82700ce0108fe367a6d6c247054e2fd2632c6a118ca4162700ce010d3a367c2418dad172a16c42d990830d2644e43508c931d3e2e4434d86530a7632e47f486031c252c760d784f519263ba45de8ebb0d360cd45d84e0186aa367c81e8e01163a45ba700cd31067240f41aa84831b5a38048a58e310a12141c5c88b950b6216ac6d18dad0d422c14583848319262f1c34d900f0766091c34c902d17ea3aec1b681231c4d368e3508c93178e13d40d78cf91d8e34bc1fc8da300e203ec78f913d062e416c8d291211ee23f64668822f1e822c2460b8f851b0a37845b48bf49b472ef46d18fcd17d204c45dc8bef19ca32cc65d80c3017e443a830cc930d41368e20b8c6520cd3b1e67c91bd198a2ef462b8bb9234a2c247b84dad9b5a105c2d885b521061a4c19c91390d42199c39d8cff1a5e3b1c2d891390b6a33fc69786a11b5a368c1d990d120c219648a6909d048e37fc0918d97175542761d985b1227216d467f8d2f1b5a368c67c8cc517562f1c12082c7213a37fc5de8c751f663ec423f86969f6744e43508dad0cca105c84186931b3e12048008ed71f66316c34a4ec78d3a194c763911b223a1a6c8a69003182e08fc71881f11f1607c408d8b391f1a06f47e64f8b839a33bc1068d250d2e2f045f78f8b15e6120434a8c1d23de48326cbc2c7218533160d48cc496672ccc6cb514d867240f47ee4f8ba07a11fc7c586969b4716c489c85b51c8a368c3508dad229a194c34d83390cca447411f8c171a5e3b1c58a82b3241e446c33384170b66420c3498d9f21223f3c60191df1c2634948008ea3092a3c7434a514d8d3a0dac1b68bab8d42198c34e8bab067216cc2d6903d21061a4c8688e310ca22ee45f7914d1a1a1a746cf8b0d1d461a6463386950c6e383c3078ca11e0a3e226d6c5b522721a842d88dad1b4a330434b869d06723914778904c9fbb03f47ee4cc18902120c6324da58b6216d489c8da4a4073a449015083a10633043484b7596ea2dcc90e52098d320f2c9044f979f2e07cc20b90c8a107420c1aa8691014242d46c892190d35332620a8cc89b231a447188d911dc2084c05086a10cee15fc67f8beb09ea13e427d8d01077a0ce401e90a3202a00f41de8beb0d422dec2f491c51b4e1a6420b8f4f1a0607c4603501599262f045dc9015163e2cec5a391171ce63f32680c691182e394a7eac1af09ea42526c8c6910d4219dc1638d910afe33fc7ea8fef00ee34043488c171ca5340668090a523722d3434e9019225e42426c8cd91058e1a4471890870426021c1aa80a10d4219dc8af86950d360cd403b8d0b16c63dfc34d8af5178e19dc2c3858f0b622f747738cf91a3213bc69b8d4d23ed3dfe67f8f7f18da3c7c8508df09fab15fc348821301423dfc7ea8213010e0d54050833516c631b478f8bbd218a0944739905c9fab3f5419c8b629fab15fc348821301423f545a886909fab2ef478f8fd5062e38126c8c691010e0d543508677035e364435086770afe2faa6c8c69b1a1636445f585871e2e2d34729508386aa1a4405090b50d4234bc04390830d3a42142bf86591f6e38c49038f4d1a1a1a4485a86a121061a748428659025638c47db82131a5e457c5898cf9039a01c45de812b04260ed434a91b9007a3f8c7708d9d03013d367a691b90256084c69291db19de37f407e81db01f1481e34e8691025638c47db8213076a021c1aa80a10d4219dc8af869517f614a47d692071ba62ef48ed8cf9039a030405f8c4b1fa61a42625cee11896) (q (ReplayFast.packedGroup 6 0x36ec19c8d310d26084c77d8eeb00d606ac8874c5da27227d4829869d0d3e0ecc3978579184e241c25784f511be06bc3488d3119ae232c4c78d6b1f3a14a44ef8a551ae647646dd8cc7189a3c3462e8e5b19d2334c8da8bad1d062cb489c869113ea414c34e872f0af21a7c1d98dbb23b212bc61384fb035e34c433290631ebe18dc86c85d30a960d4419c9167192633e42cd8be90bd2408483382f3064e34e48de903d185a2ca467c807100fe43d405e8e2320552cb69018b2d20260ce46488d791fde01c47038d4923b640246978e8f21ae30f460b8e5d22ee46a2596ca550d3a287469c8b2d1a923e3a831d13920a61a7434f91d90d2a199429484af184e1a4433b906319ea3f0c0d78fed1ebe0ecc86c8f571b76419c8ed4cd3931e45ca8dbc9df0d2a14a464984af22721a448db8c4d192e334c7b1869d0bb6194c6658f45194a2efc71d8bbb08a645846438c6e99a71a5425785290d223134679869d1a7235227b1c9df1a66298463784870d2a34cc53084af0a52309c6498c6f08b2269422988911ec6331c4838cd320ca232c7328e7518d6309c34a852920ca232c6698fed095e33d489c86911e8e0b2c16391b714c228746268c9719e2331c4838cd71c82237c3338ea108d63fbc85581f71af206a48f54e4191223d8c6ba91791e1a396c84d91b51c823a1c7478c3d1cba39f4885904b1e32362c4fa8dcd1e1244147f78e7115ee3e32635cc6b1775359634a84af1ed235946358b2498df1a542578529184e324c67a8a1d189a325c6788e61198e36244488907227231bc62c9075164a237c7ca8c0119a641948bc84cb119621f466b8e711e6e4414836909b236a39047438e8f187a397473e910b2096362c4c7917299271a542578529189a325c678869f184e39846638891120e44e434881af09de1cbc27a8c9311963da446f8f9518022f04229916119ae3fb4786917918b2396c26484cb098a41b473891051d821a7452a91cf0af215fc4fa8a1d1c6241ac4ef909b196e3c64720904b1a961a7c89c8c9d1a92298486c9181134a2e0a6a5d0091d1e30f472e8e7d2216352c53051cf89f2324c5e0869508a6458461384af0e5e3da42948c5909921314265887d09f6131c90a84f509de335c48388df119639c48828ec114aa1a744488e5709d206bc8e78695095e14a46268b8b197a309c4838cd71196331c46f8f0d1cb622447ca9179199e3984600906d1ed23fb4348898f1bd644a473d898f179e35dc46586951b121a7c89c8e31241641ac8ed910f13be34bc3728fef00e241ec6ed8ba5175a29842d38e83143a3eea8e7c4f919262f0434a845322c2309c257872f1ed23fb428e869f0a52316426484c5099613ec263921509ea13bc66b890711be232c73891051d82295434e8cc71e1a396c4488f9522f2333c7308c0120da139c28c81af189a325c6788691177e473c31e873b0c1617fc3048a6114de263c6f591291cf6349c4fa913318ba11a479c859b0b8a1724356855917ae38c42ad8b9720d6353c9098b9aa39f2f2c613890709ea13bc66b88cb0d2a12bc2948cc711be3c3472d88911f2a45e434f845318b2132c7389105199e3984600906d035e1a448e7860520ce46f465451cf8e5e2f2c27781af0d3e1a4453791cf1a5e46f465451cf9aee44e48e78da713ea321c73c8d279aee44e44c78deb22523c647418e871d1e30f472e8e7d2216468c4fe920b15e6349a760c695095e2fa427a872f035e1a7c89c86910bb6194c760857f059a43b43484ec19a4644bc30285fb1a7a305c1d98bf51b760a7c67c8ec101d64462635cc6b094213146704d0987960974684908e9b4346f48ec900f19221a545e58da121ea01fc677902b043208446cc8413082a10245d18f75171e3b4a840c0770496361c094908095e710041258b2f1b0d309e34f8f2796661a4286cc691095e18dc8ec8529209246dc86c872f2415436689c83391a723e0c34e8c1721b23d12905d139067234e47c1869d182e4364691507ba2c645cc7978e4f20f626926d0cafd1b41437680690dca2ab0ce481d4e0780720a7c7698bf50676381a89cd1390d2147a62958c689e6f3cdc44889071cae2c2a874c457226e131c62c4cd990fa22443fe8cd896ab312480d4b318d2e43d45984bf18d2e13d42928d609db734c434851418cca18d48a04ca98672403a688c06b1a212e667238b98972b2e5470090830d2632a476d8bf10d2e19dc89c8b55035e13ec27c910921d202841aa822b23d245549058f271dd234346138af30d3a0ce458e84b717da00fc6b78bb1075a0ee42bf8c951a452bce5798e311b0a430a874cb951db61a5c5aa84f909f64424874857f23ae1a7474d8c931d3e151c8194e9ba1061a4c7008b951db61a5c33b913916aa13e427d91090b9a43a42bf8cd51d3616e42dd91d9096e11545f68eb5007e1a746538d2318ce32bc33090471fe1475e76d8697172a2d5427c84fb221219dc874857f19aa3a6c70090830d260ecc8eb8edb0d2e2e545aa84f909f6442433b90e90afe335474d8bc1006609d460b91c4a3af475c5e3907f19263b5c8d650e996aa06bc8698e310d360cd415990e908023a348f191bd1e9647d2874c69b05660cd46548edb0d2e2e545aa84f909f644240d78e0121061a4c34e90e917962c547e08ed11bda34bc60b84150bb6471487d8b89096e) (ReplayFast.packedGroup 6 0x450e89c91429ddf44e47774c23a272308a66ed13919b92e9e89c8ba70d4132e689c8cb8a0b344e482c4b57a2722d5a78ad1391e293a9e89c8ea6a38b44e48e250b7a27242da8eed13923b9406689c901899ff44e467f50e5a272439288dd1392235399e89c8e669f6b44e47da4ff1a2723fc27bdd1391ef547ce89c91f29a8b44e46a24d23a272348a90dd1392435418689c9060991f44e46474eafa27244128d3d139234d347e89c8d1ea04f44e48134f5ba2723d6a634d13918d21a826b5d1391ad533a689c8ce898f344e463c4f93a2723d625cfd1391ed940ae89c902aa0a344e48284db1a27236c2585d1391a0d3de689c8c50a36344e48d84b7fa1a21a426f9cc0523a939ee73d8cbe9aa7354c34851998d3226948cc4dcf8d26084c6e751d3869a474c6f95199931e46628c2c4af214e46148204d3d898a132469e4b7796ee2dfc2408f78a1c343844658b0b173e42ea639cc731f263abc72e4bdf97be1a625d6cbad1b661a6a7edcf3319e53f965048a0b1e563f942d28aff1fb6402472e8e7d221629841b284151a113c9666789a51f22459473d869f07663db42578c271ac606bc34890131b1e46cc3fe8907131e36ec69c8f5f1e4a443c8ed91d513be01c45d692031d2232a460d8e5b179a295462e912f06ee397c6695045984e47645c68d65095e325c1e683c52366048c5e283b30d22318c8229053228229545fc8b2516f644142a48c65227e419c7fe8f5b198a3774313862503ee42647a48bd3176e1ab2592cb25236d35965bb8b7f20c235926c7cc2718f2363c66f8d5708ee469a645c0491ffd36ee1d98dba988f402462350e398523a2279bd0530d3a1a4434f854b0672413c79b90e319ba441464581af182e394c3498f1b1e4e318c82290530d3a415c8338da10d213c6e78d8c98a1c71a4479b90e3014230fc348869f20a61a748278d0d08ae41848c3914e987f30fc2e38c8c9e6f1a7c34890530d3a413c79b90530d3a1a4434f83b31b5a0ce46d7904518c6415c5bf8b7b19ba44146458c65035e419c89f8c171eb62fd45f182751ca633e42b8856f007e309470b4f379e6e158422b855d20c23e1c6138d609e6f1a7c34890530d3a41146319057209e0ecc19c854b0c6e3cdc150855f04fa3e245ae824123ca41845e19201222a2ee279bc6910c6e152c78d8e0ea22b3244662504f9fc612bc8274f878d3218dc2a58bfb1f0e1a447078d0d229d3a2652a869d18e63a2488a8e5c9f8f3f1c79b4f1993ea44d478c50ada0a2412a6cac9f51b2a42b2792c077049643fc8874cb7996e3c948da4e359d0633ce530869d14a633cc7104c598d2a11642948c58997f278434d8cbf2369395e43e8e56a04b237c8125017841a405c71a903e9f1b028419c8fed23263e346878c569c7f2ddc71f8ef696ab2d5434c50078d26084c08f9006988f29846234e219d0e311e6238e5c96df1a5431b8b6f22721a4434f8d9f0d2a420c34984b108aa14a471084bd16f62ddc5bc85571ea2341c8418b331ed2131c3494b6fa2ae1a425b8cb7116de2dd272ece5d22723a3a8dbd1b70d3546ee69891ba9c5738ac3485155a2aa1a4281dd03b0d2146568848f509fbb3f743484b2b9656465264bcc970d29450e0d39142a1ef0fc487b86a0a397472c7144cdda20a33725abcd3316ad3a9e7538e970d4146ce75391b30d4135fe6bf917c9f233e448454dcd9b9a45f261ece651ce9397672e8c3c9d4f3a9c3484d319a621a4272ed1391cb9317662e86a0a36f46dc3504d659aca1a82649cc930d4147a68f486a09fab3f543505039a0721a825f8cbf10d4145068a086a09a67199c350520fa41e1a825edcbdb0d41332e66586a09917322c350516ba2d61a8288ed11d0d4138b671686a09fbf3f7c3504fcb9f961a8267bccf70d41308e61186a09ed33da43504f159e2a1a828e2d1c50d41439687286a0a237446c35050bfa17e1a827dacfb50d413fc67f886a09ffb3ff43504cdf99be1a827bdcf7b0d41323e64786a0a20b17a43504d1f8c9e1a827adc6510d4135ae33186a099d318fc3504f5989f61a82616c5830d413db62bf86a0a057176c35051cb8bd61a82628c4f90d413c6e0508f1aa12b425462b808719f22ef462891cb205535360438d4ca0971a8427d858519fd33ee14f8cfb045e08847ba4cd38d3e334c69c8d310dca100434d904b0d2a3f8c1f883b31b7614a48098c4d1eda3c446168c291a123d6272dcd3107e21a8487b869f19a634e420089df11961a6c372904b11222fcc8a99179131e335c46f8cc71e1a396c6748f2d1ad63e7434a8fe3076636ec7ad8529202631347b68d49185a40245e68e8f18ba33c461e8e5f1cba30a468f4f5b91be34c4200869b19ae224434a89df1196263c34f880d1eaa3d6c8828deb22e639ec5d68e8319a602846c48d3f9eaa20346988cd70802277c34d83f907e20ff4465869f0766263c69c908306b221f460292031a7e442c6998a609a7f3a247478c3d1cba39f4536915b1a7e0de484b912120ed412e8ec9216a32f1a646bb89df232e0fc4350869b134a232c4c78697120e3cdc7978e7b22c62eb47418e871d1e30f472e8e7d2216412c9018a1d1ebe19dc87b84f51c9d46e669c869f076636ec698914b0672084c8dc8efb007a43cc834910f1da6403c1fc837500d6371c7708c2f03423daa669cd390766)))) (q (q (ReplayFast.packedGroup 6 0x477466690191a46399c61388cb13ea105c46f9153120e395c7e38bdf187a45e472791a11f2246ac78b91111d0646ec6794ebf8d221a646a6869b1d7e2e9c7c18c6c9d7f1a6477d86951a9a401c6c28ebf0d393c5e348808706ba12bc5ed80771e2e094c62b8bbd176a374275fc6910d3601dc8158d9f200e1a4c2578bdb06ba021c742911d1d7e34b465c84171e2e094c62b8bbd176a43346e8cdd1162e3f146cc4d858d223bec78f8d850d22224443e8c390d2a1a4c6c4910d184230d434f8d9f0d3a3c7c5818c7922a6335c8d888cb11be3c346228e6d1cea06bc03d81f301f63cac5e5902b14a612bc5ed89a5173e40646919051184e27d420b8ca5120e395c7e3918903d23f3479f8e4f23422cac4ef898f23323d7c5f48e1f1b9a42ec90191c71c693616186869aa00f420c34f4b03a0563334186869a9a9b1a4434c8efb0d2a1a7c5f78d9f1a9a1a7412582470482413c58190070d3e420c3488efb0d2a1a7c6cf8d4d0d3a092c6138bdb209e091c34c8bef04822c0c62b8d85164e1a446c289a51df61a5434f8d9f1a9a1a74125869b184e241c4488bdb173e47744658bf3209e331c6d5917910fa3f1c8d08d891cae30f4123869917de09045818d2514aa3314900837918f229b480791971fae2982662c6910246367c8278bdb198a073c67c90131c652c9e5dc900d0102464c6408b2717f638046cc50078d26401c775803d04264374591918c9b0b1a446a6869d048e1a6477d86950d3e2fbc12582411b3e413c581869b0e0201c40358bbd18922ee46c2804306ba336c71991390d22398468391569cc3309c48391d9198e398434a8d8f20aa45e460084af2366232c812906d0a5231345c68c9719e21a740918bf913be1a448a5904513ea441c19c8bc514aa2c941e581a9185a29846c488911a26263c8dc8d391e5a21f472b8d491c9e465c8b38d270d41344e34e83cd0d22344c6624b038d221a7c6cf8bdb0d362e7c8ee869d235e1a4c348869b1122367c5ed8b9f23ba232c5f98c27120e331c61e89a50d3a34948de920118f2454c8bc902523422c0c57f915b025207c49088a5510fa395c88f86911b3e1a6c6138b9f0d3a2f6c8ee8d25237a48047bc8c7903e22bfc7f68b3502623f3420b90671d5e40046478bfb21cd447e0eb806b1772465c0988a61082a3f328d7c6911a4a46bc035911f17712cd63488d2515f22ee26a6c6910d321a7c5f78d9f17b640ac7908d4d204e3b6c80c8b350d3634bc11f911b1fc2307a88dc69120561a7c6cf869917de3c846a68bdb20321a6c8138b352236091411f8edb1a5e3b543488c5718c61a6477d86950d3e2fbc6cf8bdb06ba021c60f9189200e2ef462484af1ba22c5c0218fc518f631f46cc82f717ed3c860d78d25199a08fc34d4d4d8d22021c34c835d1df61a5434f8bef1b3e2f6c6a68f2100ee091411f8c57183e46248038bbd095e43346e88b1700863f1464090f11b313c863488d4d010e1a641ae902b182e3bec34a869f1b3e2f6c34d8b9f23ba36cc6668d2320a244bc79090830d2612bc5da8ff106fa0dec6488cee976b1a445fd8bb50a52010c8e44d4d8d2240ac60b8efb0d2a1a7c6cf8bdb15fe2c0c58381f11a9a2c1c34c869f17de1a4434c8efb0d2a1a7c6cf9039047e07c4043835d17b6307c8038131023612bc69881ed1f9a33bc8388c5f17f63f7c348807703e2367c5ed8bfb044a039c0709193195a2ee45e290070262046c75384af1f9a33bc6cc84171a5e3ed465c4fdf88120b5416b90131fbe406c86f8300a0371a4434c903900ee07c4043835d17b6406c14e8d3118be46bc34984af1ffe08bc1108bfd1eea0fec2048b4518ed3ffe3488aff1ffe439c8098ea49a9b1a6c5cf91dd1b66348c7339051225e35348ef8fcd06f62ce459d8fe31b9e3fc66b5869b173e1a547f88ca51c322e6479f4bef8d222fbc60e4c1f8d222ee460f8f429df71a445ed8699009a08ac77d869f1d46367c1e88b5317661a741ae91c31b6a33e46928b571a8a1a6c7288ee916a93bee34f86910d32367c77d91d91f0231447d78efa9f033e0434e4ee9a0723ba276ac691041a02d40d38ed51a2d2ece348824b17663ab27d7c6911b3e1a648ec869b1d462f6c7d78fed041a307c3488d9f17fe12bc64091cc9f5f1a446cf82cd17b63ebc03b8ea30456434c60f81370352343c895869907a201345aa4efb8d223bec3494c518d224634628909b0d2231445ed8ea91b7e1a746998c79205633dc6d84dbf8d2208ac34c869b0d3e3aa46df83d10d3a33dc04391c318e231b2628cd9f0d212f6e3488b0b1b3d426e348869906ba013434f8ea307a247646da9007177136366c6909b1759358e6ad8e7a9edb44e434f91d9095e309c7b68d6317b631447ac8f250c6e31648848cd51926391c882913e9acb44e46b24c9b8d32152c34885c71936383a856d1392159412e89c904a98c744e463151e9a27247a27ead1391fa940e689c90389a5b44e469651eda27247b2705d1391c15319689c8c6497e344e45f84d33a27234ca907d139241d3d9689c8f650d4131c689c8c710d41372e89c8dca9f5f44e47d74b7da2722df26d9d139227d2fbe89c8bee999744e4665516ba27245aa88ed139223938b689c8e2c9fbf44e47ef4b35a2722cd2759d1391d65333689c8ccca39744e48e54fcba2723f2a67bd13919ed) (q (ReplayFast.packedGroup 6 0x461446584af10fa43446138fc711222fcc61c8d89221a35d4483917916162e7c5be8e4f199e422c4d191651cd627d45ca8b3d1a5e2cc48de8d3b010e35a48b38691101a3b6c465920f11222fcc43e8c390d2a1a4c6c4910d1aea4344613890722f212bc7e38b0b173e2df47278ccf1cca41b44d19165211639ec8568a551d063d5466b88df0d3e263c83e91491d1247544fe87fd21194516348920f19421a542579167173e2c2c8a284e71c3634348a74cc79616483c34a8693095e309c5ca8cc70aae43a2663cb0b241e1a5434984af21a22e548c38f93198e418259ec6911db6483c34a86370d264614465889117e621f461c8d89221a35d48688c27120e45e42578fc716162e7c5be8e4f199e399483689a322ca422c73d8087215a29545ca869f17d633fc8258f79167a1a4458590d1173e33fc7bc904b22123b6c90786950d2612bc6138b7d17d6232c4488bf310fa30e46c4910d1aea241c8bc8fc71c9e333c732906d134645948458e7b010e3d5431b8cd711be42b452a8b950d3e2dbc781845721d2263c40687fd13ea42ec88c8c3118aa3a0c0f891d51a7627f483e908d1d112cf683091c518ca331c60b89f51cd630c48b681e91ad2263c7418b3d22ce34ec8a491d513fa2f8c5888f10a15b2e5490786950d2612bc8688b9f1616414477790ad1a8a309c665902b17d636cc6b584171d761a4434f83b31db643448f68b0b1a8a105c5cf905117d636ec0438c3517ea39bc14f91df07fa0fe467d4ebb8d323aec31b9109010e418422b90e91ad232846758e1b0a06391c2738db919cd480e9018f3313bd41f6348898f076645247f5920313be41f45794d418d220284664914f1a823eac5848d249c9f1a4c6c488cb120e395c7274b958d22380434f50d1a1a21a4277dc69106863612776c1af034e3bb2907c691241e1a6c1a18efb172a1a7a907c6910456483c63c81af16161a7c5cf91d90d222e5434f51d98d320f448ec8ead0d3a348c20b91c0a41f1a449078b0b0d3e2dfc777869b1e42473423f921721523acc8a18ee9177a314c3488b950d3d450e3488f21239a450c34f4eb38d222dfc7598f2116163bbc34d834300ee2c0c03f9123082e0acc7fd52178d222dfc7598f210d3e2c2c777869b068601dc9078693242e3b140928bbd18da01fc891841705663fea790c6910d3e2e5434c4e858d221a6c1a180771d0a3c8411f8fe1183d2dfe348869f0d3a3ab45bf91d9172a1a625bfc69121a21a72907d20f0d3a2dfc348920f0d3a3ab4348869f23b22e5434c520f8d222c2c777902b241d2dbe348869f172a2dba61ac69106721a4460b82410d3e30d45858bb30d2a32448ee8d2f21ee412c7bc91c5235e413a8eec691186a1a7c5d9869504822fbc6928b0b173e477412391bd19de315c78a4c358d220ce46a6504f8d220284348824718ae1a7c8278c17161630d43488b0b0d3e413c1238c571ef238048aa4c35986a0ce48fd8f931c1240ea8fdc691238a44248fd9136a2ab38248aa4f158d22090460b869f209e31d40918f15201a30d43488339177200cc7b84bb98d222ee45e18d11164647148848de5226d30d624184812389331e3488225120e08ac4488cc7186a2f6c5fd86951d4e232c7328eed18f2454c8bc902520da12bc6cc851d0a323fb40d78d890aaa2f1c5bd8b81173e1a7c63486371d5e3aec8e28c0b214e36cc79d898f177e44e479b4bbf8d3a295460b8cf1177e451489d83b31e5a27d45e584e71cf231646a98e4f1bd6356c6ca8e8317c627f46bf89df161e01dc8598c1e97c71a448d1869d0766295419c8be31a923bcc62351af8d223de47c99109035e46c457f8b0718f21a7c5ed8b7b1782120c8d78693184e3b5c87490e702622be45dc50e997f608ac6cc90e90d293616348869f1b0a0ecc34c8d4d1b3e2fbc5ed90d1173e45a487286911df61a5434f8d9f22d22f6c34c8d4d200e1a4c2578d851dea43445cf8b7d23ba06bc6dd869107661a648879100a1cb33fc5ec90e502461a447019124a21f1a4434c835d15fa01c478f8311221e0c5417782ed04220864618822f220545a634889a51df61a5434f8d9f0d32361477a890717b643445cf91dd1196353480386931b1221f461c8891221a395c8b48baf186a36ac8bc91a1095e2df47278f91187a2fbc6bb89f51cce29548d58f2b035e3e7c4ef8c49160a03ec03886910d3e367c34c8ef5120e2f6c8688b9f23ba2ebc04384af1eda02847008e031c623e346958dd29e571a444d286991df61a546a6900710fa30e444886931b12443461a869f1b3e361477a8dab120e45e45ed90d1173e47744658e5722d22ebc8d08d77187a27d42578b7d1c9e3e448d58e671eda20348b288df0766335c7aa90f70ffa31548ba8f2b13be43fc6c34f2b8d2229545d68e8313ea27f48688c492406397c79590e29f3f351c60f812306da3e7a5becc7916fa2ddc74a8dca9a572fec6474c498d2227d4483869906ba0ecc4d28c491a5609fc5308039226a3c648ad8e831d0e397473e910b234627f47008dcd17e2393a733c6910d3e367c5ed90d1173e4774815911d225e399c5f58e6f201e1a42737c69115fa2c140388f1f062230c4737910f062a3e6c1178b1a9b0b1a4477d88910d321a54803887d18721a4c6c4910d186a1a7c6cf8d7717b6269434e8a53205636146248ebf173e) (ReplayFast.packedGroup 6 0x395e757869d1ace1a6c82889df241e224463c8e692362232c5f9915319ae237c841869310fa30e45a08f0d188a39b44c78f9d0d2a36245298b0b0d3226948cc8cb71cae420c3498d6719c21a6a72bce0b184e27d44838e571f8e438474191ba98231a5429484af1822320c26284c71eca4852670ceaf0d3a40ac6704fcd96163abc34e8c791ace1a6c5cf912f035e3f32670cb9f1d5e1a748288cb9241e1a542578b0b0c1a18443038c2719c234f464051bb8d3235dc6798c27120e46ea6b3c691241e46c484186930d2a12bc5859013035e359c57f8b0703e23a9463c81af21ce037c07181eca1cf439c348834300ee483c34a90830d2612bc585822501d2464c6404d678d22359c34f834318da37148d88077241e1a548418693095e2c2c8098529035e3abc62690fd15fa3e0c6818d1519d23bec3488c17241e1a548418693095e2c2c809847f1ef23e4c757869d2212116477e8e3f23893456348869f07720eb41df8c17053e483c34a90830d2612bc757869d20560d0c0d791b11616404c03b8d151c1633b48c18c751efa474c0e781ef21320b5476183cd08260bfc0ee8d82a1fb1a441a190fd177a2ca463a8bcb1a5e3f2c72a8f7a98db1a446b38eaf0d3a00e463682451fce38b46964c6d8d22483c34a852921061a4c2578c4d1d5e1a748158343236201dc5859013035e43f45de8b2918ea2f2c6978fcb1c1631b47cb9139217d3e5e1598f969acf1a44907869521061a4c2578f791f261a6488485cd1ace00fc8bf91949acf1a449078695068601dc8418693095e2c2c8098d66a107420c34f4eaf8d3e420c7574bf18d2612bc5f88e4e9d5f3abc4ef90f70ffa1a4476d88cb241e22445f9887d18721a543498d89221a35d48688c27120e45e42578fc716162e7c5be8e4f199e39948368cc7134a45947c88e7b215a29546e68bad1d063db4050869911be34fa87bc6911db6483c34a8693184e12bc6638f6d0d321a7c87b81af172a46f484b8bfb191e43d46544eaf8d223abc87b9061178206bc7b68cc70d322c2c90786950d2612bc6138b951db61a7c6a38c1f165e42f46cc8bfb212f1a44050869f212e32a287bc6911eda331c34c835d241e1a540438f55101a3b6c465889117e621f461c86931b1244346ba90d1184e241c8bc84af1f8e2c2c5cf8b7d1c9e333c732906d134a45947c88e7b0d3e2e5466b88df215a295487b91871b2635843fe91c9191631540218b311ae642dc5ec8ff31d621a427f9c9df1b9a3a445d691a31d0602847f990972012397473e910b14c20f2c6648d5096631a448c389f5166243ac722919f1d62277a598d16516622bec6924b318d2227d452a91bd1662338c78c91351a76277c741920322ea397c74890e29d6301dc7588ba91a4a048c60f519f94aa373472f8e91175a467c7418e8918523c445c28fe49d5f1a447b6920f0d2a3abc4fa8f55101a3b6c465889117e621f461c86931b1244346ba90d1184e241c8bc84af1f8e2c2c5cf8b7d1c9e333c732906d198e26948b28f911cf61a6466b88df215a29544c78f5f1aee42ec8ea92031d0627f474487fd21193abe3488eaf1db643445858b9f198e318c66e9067035e46f419c8d849edb331c34c8edb1196483c4488bf310fa30e434a86931b1244348688c27120e39946ba9179095e3f1c8368b0b173e2df47278f6c998f1a44663920f0d2a3b6c465889117e621f461c86931b1244348688c27120e39946ba9179095e3f1c8368b0b173e2df472791671eda4724143869121a21a7c1d98c3517e9459e90786950c6e1a4c6138b0b22ce12848c28d6516de17348b5910922fd4616348920f0d2a2c2c34984af21a2309c5cf8b7d230a1054530840908263b6c465889117e621f461c8d89221a35d448391791f8e393c6678e6520da268c8b2908b1cf6331c0438f550c6e42b452a869f101a452c050835516e22c448188fad22b645248ba8bad1d063a1c72e8e7d2216480c6b99081193545264d1898f2291480e8ba9202a2cf1a4490786950c6e1a4c2579167101a410458590d1184e2e7c5be9185082a298420484131db6232c4488bf310fa30e46c4910d1aea241c8bc8fc71c9e333c732906d134645948458e7b198e021c7aa91e9215a29545ca869f22960d545b88b11229e32248188f111a9234341d59081193639ac7418e871cba39f47ad86911616483c34a90d1173e2e5434f8d1f1b6633fc8258b9d1d5e469c77b803f228e375c8d7904e9eb7442c8a28f5b17d641f2840c6911db6232c907889117e621f461c86950d2636248868d7521a2309c4839179095e3f1c5858b9f16fa393c6678e6520da459473d8cd711be42b452a8b950aae15544c790612292475487b8d93175a1ff48408e831d26277c74391a31cb23ca28c2c6911db6232c907889117e621f461c86950d2636248868d7521a2309c4839179095e3f1c5858b9f16fa393c6678e6520da268c8b2908b1cf6331c0438f5523d218dc66b88df215a29545ca9185167a45b46b48f5b1a3e2fa47768ecb22ce3284406913b0ffa31548ba8bad1d06431c4c783391d262c446a08f111a9229848d18e209ad31a44585920f0d2a1a4c2578c271db62e5459e8d2f1662021c31b90ad0d3e35a470d9167182a472c64d8339218e44246908bc3048e0d5412080a116223b1a70dc6911db6483c34a86370d26))) (q (ReplayFast.packedGroup 5 0x1a6c8678fda9e671a444fa89fd210621f463c88df1f9a20348d888cb1eaa335c90788910d2a1a4c6c48e4d131e3abc79986910d3e31e47e68b33120e263c7aa880d241e1a5484186931b1221f48d88cd711be232c7578a530d3a224420a8fd51cbe01dc7154f3399e63ccc82f4e5f9346301472689f513be417c72f8c731852423465891349cd739ac5c28d94a04f1a448d88c7919ae483c44888cb17e6454c46f90830d2621f461c8b411e1a311434a8d891f9a3d544068cd9131e3cb47348e6d20da12bc7bc8f931d5e294c34f8483204e1a644d19109244a3cbc19c87fd1c9a422c73d8bad1d0640a49078695204e3c0a814c69113ea237c7aa8cd70ffa3934529869d01422ccc7ee890720523fac4fe8f1117221a42788c69b13be417c7888e5f185231ca5d6c6911eaa39345d691d5217640a2813c691236231e466b920f1122232c5f9915311be420c349887d18722d047868c450d2a36247e68f55101a33644c78f2d1aee1ff47268deb1ab6409c5d68d8d23aa277c6028fa9120d409e8138c230d2246c463c8cd7241e22444658bf322a6237c841869310fa30e45a08f0d188a1a546c48fcd1eaa203466c898f1e5a39a4736906d1aee120c7c98f79204e44243fe8e4d1bd6358c7578a531d060ce422b84af244a27d48b186911eaa335c6c48e4d16f601dc8678e3f19e6083479989071be5458e34d89df22c627f48d18b9f241e1a548418693095e120c7c98f79221244dc757869d161640ac8f486371a8a36cc61386070c2243a476c8db92289468e34a8a610c6e468c6a18cf0a1772ccc48350278d2235dc24191b118f2335c907889111962fcc8a988df21061a4c43e8c3916823c3462286951b123f347aa880d19b2263c7968e691cda41b48cd84af035e3abc5298b0b0d3e26947978d5b1ac6409c4fa90bb1dc63a0c8dd8cf317ce3ccc7278f5f23a9409e348902709062f048d89083241e1a543498d891f9a3d5463c880d19b2224443e919b095e06bc757869d16161a7c7718f9d2056416480c8efb1a5e3a12771c69106ba0f2c771841504ba302490491c1200a36dc0739095045e088478f83152015468e529869d2346442c7458e5d22b239f27e6cfcd03e236143488b0b1d5e1a7463c8d670d362e7c897920f0d2a420c34984af20263de47c991090672021c6138c8118222fa48b680a101c6379c01f91312429361634883391b093e7634d920f112231e473491b111962fcc8a98cd711be420c349887d18722d047868c451cda263c7ce89df233232dc7578a531e622eb4741869d20a22c2c8dd8e0b13e93f36907869521061a4c25785291f9a2fa472b86372091) (q (ReplayFast.packedGroup 4 0x335c907889111962fcc8a988df21061a4c43e8c3916823c3462286951b123f347aa880d19b2263c7968e691cda41b488489a51e5e1a646bb8d631d5e294c6ad90191cd63a0c4fa919b095e06bc585869f1dc646ea7bccb910d2140663488b0b1d5e1a74884901906863de4813921b1f2631946a6911ca033406434d51098d221a7c700869121061a4c757869d241e1a547c98f792212409c8308bc723e646c463c8cd71122232c5f9915311be21f461c8b411e1a31146c48fcd1eaa203466c898f1e5a39a4736906d095e06bc5298b0b0d3e0ce47268e9d01421a6c4f0918b224e32fc6f591e1120e393c8b98d8d1d061ff47ee8c051d2238dc6798cb9176242528f0d1e10d2137ae3488f2f1bd6268c80b8bf09c9b1a448139061178e263c8d89083241e1a543498d891f9a3d544068cd9035e2244585869f1c9a3cbc6f589a317e22fbc5a18c1f226139363fe8e4c99731a4481390611d5e1a747c991f31ef2486c20b8cb91dfa4472898cf79204e486c7c9910920c23abc34e91310d35393634890830d263abc90786951f263de4884902720c2486c8d88c7919ae22444658bf322a6237c43e8c3916823c346228d891f9a3d544068cd9131e3cb47348e6d20da294c34f8e4d225239ec7358e831666241c6028feb1e66433c898869ca19f) (ReplayFast.packedGroup 1 0x5c8869120e6455a5c8c6911722367a8abc6910d2e455c5c8cb910d3638045858eaf1dde1a725c8cb910d213806348869f1c021a447bc91b118f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480000010000000000010000000040000000880240000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480000010000000000010000000040000000880240000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480000010000000000010000000040000000880240000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 74, 77, 87, 91, 122, 156, 204, 231, 234] 0x480000010000000000010000000040000000880240000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
