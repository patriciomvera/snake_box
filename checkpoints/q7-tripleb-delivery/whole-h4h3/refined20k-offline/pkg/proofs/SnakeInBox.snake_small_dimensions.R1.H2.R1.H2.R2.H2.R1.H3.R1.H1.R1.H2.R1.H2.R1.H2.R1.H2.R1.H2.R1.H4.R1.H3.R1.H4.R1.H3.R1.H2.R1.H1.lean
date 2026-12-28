import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x11718d) (leaf 0x13783e))) (.fork (.fork (leaf 0x108159) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c51863)) (.fork (leaf 0x16224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842f85d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x10815d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61d439863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1151c5)) (.fork (leaf 0xe619c31823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15629451883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2f45d89b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635469853)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc35863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x10c175) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1422741081d)) (.fork (leaf 0x1622b44682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1622bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f63746d8cb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16b6cf29c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1766e55c8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722d44c839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10616f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x72064)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x167ec829a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1151d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1ca2d452825) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842e851) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a839) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0xbe15c2781f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb1d5c2b6)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235469855)) (.fork (leaf 0x1021c437831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x133836))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f02602)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x202384688a1)) (.fork (leaf 0x15e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x16a2b452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e859) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10915d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1181c5)) (.fork (leaf 0xe61ac31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1726dd2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x14224447889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123896))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c31843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1be36c678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x107131) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13e2744d893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x102175) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x109147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16eed629e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c61cc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b899)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15629c51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238a13cc81704dd054e0a98b1284ef20ac4014275913229da139c1870b0109b658488170e7a09b2138c539162d09be4dd86690d2909b658485e715221d82135c315061e057a134cb1508fe121c04984a502c9096618f825884cf05cc37e87390ded09961ec83d502c9098e3ec825e84c3239c5ee88ea84bf23dc478816684bb159c29a425b92ce096a0a9c1531262096e4b5816684b30c640af408f811e1f3212bc799178e1e4a127c45b08de2c54569824e84ab04dc09c816484a72c342b480a9045909462b48534849f21745208a1c849b14d4125c38b0712057a124cb0d046e2d8c1194153962624b40a98930848f0b2c19a422b87020dfc0af41c7921e071a114c35b06c20592113cfe91ff106ee0dd8e18844b06ec70b421f8376385210ec1bb1c25086e0dd8e10831f063c6984219831e34ba10bc18f1a5908560c78d2a8427063c69441938326348a107c1931a4108360c98d1e8417064c68e41f98326346a0cbc1971a0907de0cb8d0283eb065c68041ef832e33fa0f6c19719f907ae0058cf483d306bc64f41db835e32720ecc1af1935075e0d78c9883ab03ec63e41a1834231b20e9c1a118d506a60d48c5e836b06a462e4195989e06d40ca8c4083a306d461e41cf96060bc20c1cb030305018e5818062839b0b6c4328b148397267c5f389a283932c1c055843d0251071e4eb899c838b0e1c0af41c382e218c448b8626838304b458341bd9c5621f471641bb9c1a000470741b19a0e1c2c684402d960e04a4016812e835b075c3b4405996220cd402c833c833b31d463b819b8c762c2a056c0ad1619065e67c817319f5064e68b87151a3106466838b5f1a11063e692817d1a4d06363358b0e822b33946718b59197103fe6668115199d002e0058cdf199a333c08c800b033206bc66f80ff191e327c658800b035e03ec66f80ff19c233146638cb9195a32740dd8c8c8233328c5aa8ca481ff333c6668c851692321a005c1bd01fe06bc6508199192606b464181a118e604640c781910326065c0c6800b1fee3fd4601400b801630420c6c18d183d065e0cd8c288327065c61b41918326311a0c7c18f18ad04660ce8c6481ff06bc0cc80fb034206a465a8cb71946329464f8c8f192232146438c7f18da317c08c8195032230fc6208c3b185e03fc6164119989e31246258119036106f60d7819901f633246658cb9037232c464f8c91037731f463a8b4318ed06e665c8ca316a232920dac1b5185605bc61641b5832230ba0d8c6b1160d06be64a8175192d066607d81ad190103ee0d781b1033206540c88c5118a6312c61f8c41187630bc07d8c2c836306a463041af834231ba0d6c1ad0352067463141ad834231c20d4cc590006316a0d0cc6702e231a20cec18f033231520c7c193031e31120c9c197032630d20cbc19b032e309a0cdc19b033a3fd47f98c00833b002c607419b831a30720ccc18f032a310a0c7c193031e30ca0c9c197032630920cbc19703323fcc7f88bfe8333002c6064197831a306a0cac18f032230c20c7c193031e308a0c9c193032a3fc47f78bfc832b002c6054193831a30620c8c18f184206440c98fed1fd62fe20c9c00b180d06460c68c14831f063c0c88fef1fda2fea0c8c00b1811063e60b818d9606304a005caff180900260048ba1001506260048b9f0015061e0048b9d001506160048b9b001506060048b910015001e0048b75001500160028b33000d05f60028b31000d05d60028b2f000d000e0028b2d000d00060008b2b000505ce0008b29000505c60008b27000505be0008b250005059e5828b01163d05965818aff163905865808b051635057e57f8b031631057657c800a82b727cc00541599122001a0abc88f000d0556445800682a7222400341519106001a0a7c881000d053643f80068297212400141479082000a0a2c83b001505063928006827f1c7c00341278e32001a092c6ed0005048e32a80068243191c003411f8c8a001a08ec617000d046e30a8006822f184400341138c1a001a087c60b000d043630380068217181400341098b9a000a081c5cb000503fe2e4800281f7171c00140f7800e171400240eb800e170c00240e9800e170400240e7800e16fc00240e5800e16f400240e3800e16ec00240e1800616e400040dd800616dc00040d9800616d400040d7800616cc00040d5800616c400040d3800616bc00040d18af20022067c44b001103361858004818f0c2400240bf860e001205ec305000902ee181800481730bfc00240b785fa001205ac2fb000902ce161800081630b0400040af857a000204ec2bb000102661598008812f0674002409583360012049c1990009022e0cb8004810b0654002408383260012040c191000901fe0c7800480fb0634002407b82b6000203cc157000101de0aa800080eb02fc0024073817a0012038c0bb000901be05c800480db02cc002406b81620012034c0af0009019e03c800480bf01dc002405980ea0012019c071000900c60378004805f01b4002402d80d60012015c069000900a60198000804f00bc000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2c4a242c17d0e55120e0b88086866b0cd4588448182de00d2199c333162111f62438b1488ef11f458a447589062c52239c481162911c60c2852483cf079c58441e183c22c220eec1dd1611078e0f18b0883cb079458442b982e61bda118c231161908ce1198b0c845f08bc5864007800e0ae2237c33d16210cee19d8b10866f0cdc5884469943e2c52233ca211629117e3b38b0888b31d84584445594462c52229c18915ed00260048afa88a3201c587444f8f9a2c2a226ca19162904ae0958b06825304a4583444b8a6e2c5a224c6c1160d111e0b8862687ff1aec58341f590122c3a0ecc6bf160d06a64018b0e82331ffc587404f801216b2026c04f009a2c442f68b08819707d40658ced022a338c6728cef0d9e333c6698cbd0352328c0c68ca481970ffc0ec8ccf199a04640ec8ccd07fe032c0d48cbf194e075c1da819d03a606d41ef81d118722ce461d4119997232f408c81a88197328c0658ca4888b2c3c4008bcd1009077e0ef8b08887726d421bc669039510be191832902bd10b606f80db02bd10ae40886390d31109658382a700b604a220ecd670f4a35a220dc45f02bd04be0978b06883305bc44d85ff0ba9103e558840d94f62f9453943df87be31320ecc1d919ad0dd61ba8fb688070dd47da43ff83b233620cec19d18f10ed61da8c8887fb2c3405582a704590d8e73f83631d010fe6768896d1da5051e4cf8147064d0fde016816487eb1ecc108816707d300140b243e79be606646f843e39b8e36946d643e19cfe23e4740433986722c421b5c82b0ffd0976588833d166e0ce20f5ca8b06d505fe0bf8b0c83b725a44b28b2283ab097458b41b9962a0b5c2a5847e835f14240d284d4833320bc58741978ea21d4c0b04193962a116c26e847e832305bc2ea418f8e9a1d140b0413396161f545e287d08223245c48a816081ff2c1c0e08b47026503ee4d08bef1339002e0c883e1031e064c0d08d15032e076c0ea800b01f606640d78cf519c633dc65181b901fe3294672868118ed03fe63e8c9101fe32946518ce519c6321464381110d422c1a07fcc9f191a32746598cc501fe336a0eac1d5195a07ac08a8cc083b707ac08a81db198a33740058cf687c30eec69f41919aa635441f08d410322350a1f0c1a11a22083c10c81f7877634f20d0c1f707c2076466e81a103b6331a1f0ccf303b2335c6668ccf19e233945ad8ce283b306846618cc1037206a60ca8ca8834306540ea8cae832b07641f083e3034206a41ef819487c7067463d43e1876a322a1efcc490c06312a1eecdff000e38021edce39000a38ea1ebce47116e39221e9c3d3160e3c2c2208f0887a73c244f48f0a879b0f4c1e68b151f062a6c7c043d396220f4c1e68b151f022a747c143d396123e0427b8f82879b3e041808f8286eb2c5c7d883751f5d0ef67ec81891fb507a67f080091fc5076e0ea8cb303d20ed40cc8c8e83ab076c1de819d03a90ef61da8c8c877734cc58787551a6908b61168b0c876f1c243e643b5990a02b464343ad99c6339437186dd02cd0e8e589837105960ee21cfc5db0d290e6e0b3839782ea05921c9c2e706460b1a1c8c5e10ed10dae53d8be914e9049e1b588f9162104763c98127023a059a1c7c3830fb60a1a1c3c92b1625049e3c781270f250e0e3ef87e304bd0dfe1b6836502c908d65868235045a028c0b2823f04722c821becb1100920db419b4379814605920e2c383038908de11b8b0c86eb15341a98b1486d314ec58b4367878a02e41e543578ec62c221aac73f161d0d4e56a8b0a86a31b240b3434f96220cf402c8b15090e11fc063809302c90d3605b8164869713642708b20868f05fc1164343915222bc0b04341894a129c0b2433f88da11ac0af4331962624c45ec8932823f2c1c35f811f0d750cbe1148336864f24b4589432194362c5218ac6df0dc22c8a186ca43147e28f452081670db21b6c591430b9ebe29147b0430984b60f1c183c97912fe059a182c9a5177e269a181ca0714e50c062798a9316210bfe0b5827c85570dcc15542fd8b2e2c3c33488170e5e20bc40142fb913a058217bcfb90ae23eea17ac81710010bc65028a0302c10bae6b68d8285d3277c4d4413182622c1a16fcb0f0e5e202216ec93516250b6e43d8ab904f50b2622a814a858b1bfc37b428d9f2e06147cc428188b614fa01eced107b63b4a01dcf5f1ec2294c52a8166807304cc583403780722c2401d8b11152200dc01c8b09007600f4001816f051a0a0458542c382ce216449a42c186e614ea096cb07168a04b2140cb11137618cc1404037806e2c3a15fcea31d71060678b81811e310af655a8a7e85673efc1594037806e00f401d8b11007209e458442bb971214f215bc45b0a6d0ad628b82f4852f0a5c7e542b3852e3f22151c2a316250ac651f8a3d1645052e2a5853e824b052c09242818c5a0a02156c2dd10c62c52155c54b0a710aa63828166854b1ee437b42a3876a2dec1db42a18f3e1e8c591429f9ebe12a47b0429d96121dcc3c08762853723b45d688ea853325c459142979f86061c7e242938e662c3c40b882b0cb62bc440142918cc61a52147c73314fd0a3640d8b0a850f23cc47a8b2285032c2458882810dfa1c0c0b08167113a2134468428196121d845e4875e824b04940b0427f90ea238a13ec48316f6121213dc8e517c2)) (q (ReplayFast.packedGroup 6 0x167631b89368b3717640c842c39626054c12d8637058516662f186c90d35112658386c70c7e11222cbcb1310be2b4c19345958c72206c34a435395ae0d4c58945918236045c34b458f920e240c5914553962a15042a9458d962a13945848709153a119a2c5c80f05bd161e25d856916190b660e682d9162516164d789bf0561160658884e500960cd2118c23116c208ca27cc223044213e22bfc80f0e5e202a0f3cb0903c22d740f3457d96260b541ea83b88af717740c845798e8e1d0c0b045778356057a2bac4350192102a08ec8e311ce053c08e45738e761cdc0b0456d8bbe06422b5c749156a29ca2b0c33716f20cea2accb130c622b4c2ac455f8cee2044363863313761a62295c42d0a550b1639b82c48ab32c4c42f84e88aaf059c12f887111d9154e58a845508ce216c38381668a9f27e44fd81608a9b21542524123962618dc2588123091907d60d28b09101e0d540fa439390a60e4a29ec9f90a7915065208a4302cd14fe39e8a8b14fd14f642b83928837117420d453b8596123a164c2c9162d14e658b8569097614de111822102bd14d658880430a5114ce167848e82c705ec0b141dd83ba2d940ef452f83fa08040b2452b886a102a294cb1105ae13c419a435386a6154c58a41eb8e7a07aa293c041037e120228bc66f088d13e6195832d02bd13ae27589b708422c4a275c9bd162107360e68861162113a658989b1064d1386587872f101e11421dacf630769132679d8f54894f3cec7a7421d9e563bfc10e44419dae3baa1facead1d810f9e7428e9a837b06f473743dd9cb639ba1edce5b1ce90f5e1ee83d6879b36f46e843bd9b2636a20f6c1ed1b050eee6a38d5e8437351c6ac420b83a60f9c74341d3837a0f6c73841bd837a074c105821b1c4506f60de8e5c83a70eec0e984eb1bd10eee10984e91ba5084e10984e11b7d084e10984c91b55084e10984a71b29084e0f684411b0907b601a83bb1add00d601a82131ab500d60fc81ed1a910036007800d02de0174135803487370db447f890906ca0e6a157c7ab04120fd2152c74313f605cc38987010549062640e818913862a7c5688af683170abc0c540658a2e01921bac5a30aad0a2e2d1828a832b065427c41b5832a334c0da83cd19d507e60ca81f9077a3352146c28d06e913ce14684f289db13b427945259eb63dc2291cf5d1edd14867ad8f6e8a3f3ccc7a4451d9e663d1a28dcef5044914667668ee48a2b3b3c77145139d9a3b8a288cea31d75143e73d8e908a1b39f4748450b9cfa3a4a283c2171ccd06ee6ee81ba8a07377c0dd44ff9b6a372227ecd8b1b3d002e0058d7a89f7002c6bc44f999a607e20cac4f9032a32aa27ccca7197d07a67e781e884333f340f4420f9f9e3f520fbcfcd1fa9032e0658d6283a3032c6b0400b8196002c6b241a183a2352a065c4f903ee086410780cb0342344a27cc1d11a9d13d60e88d4c83d33f440f442979f820a5a1bacfad06e913ce7d5837488073ea420144ef9f4e100a146cf7f051913b67be828c87bf3dec1ef43d39ef20f7a1dacf77076908967838224843f3c1410f41819e0606041e98f108303060478f43e79cda0f6e0de8e58842f38a410b42159c4e0852106ce2504190f5e710820a837b086c1eb83db1c3e06f471743db87b638f21ebc3d71c9506ee6f781ba83df37b40f741d79bd6075a1eecde703a5086e275821b07ba37941f38df487bb0f7470144eb9b9e13a66dd84e19b4e13266c884a79b0211066b583bb9aae084e0f68d4483f333a40da41ed879a0eec10981f91a16339c0f643bb877634da1e6ccd1077b329c65d419d98760672113cc39033907a611381e9077a3f7a0f4c1e91fcd089e11383cd077a3f721e6c1e91fc90a361468f95079a3e2a146c28d1f410f7e1ef8f93079a3e221efc28d1f3d0ed61da8f91079a3e1a1dac28d1f39089611283d31e2908960c08f22843f087c1e98f12843f0604790421d843a0f4c787421d83023c7210bc217043a06f471b421d87b6391210bc3d71ca5085610a8217037a38d210bc3db1c8508561eb8e50841b083410a81bd1c6508561ed8e40841b0f5c727420b841608340de8e30841b0f6c71f420b87ae39320ddc1bb04160f9c6fe420b87ba382a0f7c22503de0f9c6fd41ef87ba38220ebc21f03ae0f9c6fc41d787ba381a0e9c21d03a60f9c6fb41d387ba38120e8c1d1042e032c687820c83a30eec69d41b5836a085410581ef1a1906d61dd8d38833b075c1da819d03a606d40e883de869b1c34585433d93d2110458342c780022c4419e8059069a0b1a126cb170ad209321c9c001114e21dc425439180020e4a18acb090f420e42043c171018602940434281962e152c14042ab85562c5a162c17305890bfe58a84a705fd0c3651e8a3f062a0c321c6cb17071a09420e1c67d0f76070a263c3cf168e0f22262c99f177a269a260cb0b0faa2ecc3e9412d825a04c213ec27d162903060ba80c0897b14f458b44bb8a6a2c5a25ac53f162d12c63e88b0a895b1f3c58544ab8faa2c2a254c76916110ec61d88b12894b0004425449b943a2c520c3c18715c112660028892892f06242d2449590022c3a249c933162512464978b1283071c540c1448f80020b1a246c9311625122e46c8b10890f235c588447f88fe2c520b1c17302c50ebe1d78b1287670ecc58943b98772) (ReplayFast.packedGroup 6 0x16ba2c3c4dd0b1914ce2c58b0e8a4f2c5c3de85868a2f1eec3188516872724541c94457863e149a0a5cb1713ee281c0a58b1485db115c17685328aab0d4c2aa420580b60812363c8ff06fe242403246278972189a22ec45d06e20b3c1c845f18be22c4a362c7b90dfa1cdc15c45618ac22c4229ec9150a790eee0d883ba8d872c1c04f812e8d830ac418688190d311afe45a88b302c11af658b833f0895087e778821e8d77281c22546b98d722c522f3c5e70bd20cd235cc5410e0e126a2e1cad108a51476230846302bd102e21c840a82632c1c0978b3d02610ed61da851c840b03140d185c283db00d40f682eb040a355235bc4e50ba60cda359c9b5134500e6583812f167e00e2358c9f7155e14fa304cedb030318247778180846308c4586436d8f420db2357cce519c6050c2ec8b068d431a940e589b10d411ab656684528d5722ac34246a987c22c42220ce7f170a3a0210ec44104391a9648c86a48d4f03ec352c37316251a8e0d4819904651a861b98b128d3f188417dc8a305f512f658b844b171612f2349c67f0cfa0bc2348caf3161d0ffe58389df07fd1a3e3a88a0514e51a364da89a886a70d4c585468b9562063c539468986e62c4c48c843a817f02fc0b246879b5a3702342c9a717722672193c327162516b612a85ac8d071c4455c8791179a1e52340caa91566076a33dc91b123a058233cc8b31236267a26dc041066912b626d84ac8ce3206c33846758bfe1cc4339c5db032119c64dd85e70d2d19be4da899e84ef09dc587466d9b6e17d46dc433796220ce45bb833682db05b43858b088cd7030c062815e8c4f12dc0b28a530c4d197e3038f4283bf02ac16c41ab961206ac0ef465790262a5c22946558c6a059a329c67f0cfa0582328cb1305aa0eca327c129169a04aa31bcb0f0cfe18da326c87d098d0b661e58b7d0791073616c81cd16210ece58983b916820eca31bc0d701a618dc587464b89d6267a324ca39178e28ca323c0ab079519160558b068c8708a419c463f902218e434a41df961213940ef463b80ae059231bc80f0ae612520efc04b03bd0cbe5888313065d18be12a80fe8c5301540b246278006059a312cb11162a0b5c1a7462390f2129216dc9d705b5188633489bb133d187e588841f0b01153644e854c8c3b107c305428f95622284147461b952229fa30bc1990c2e2c3230cc72f04ed185e055822c84f3179c13c4615961205b40f14613815604aa1a6c1c100d204a20b6c16d069a2c52308c211005a0d9c0b2460f9cd63a2474583e11cae0f72108cb07026e028409742099ace35a4104821102c9183621e80ab07890d4636383508c172c4416b84dd066902160ef808503c1173609d813d1641033606681648b7b20ac2bf42b7962e152c15b45a38ce61cec2fe856c8a372c441998b8306750ebe58983af170e0ec2283c9df0cee26721f9c4eb067a0fcc4d342778cee09da032c17d02cd018e03282b500c600440e744f5962616f424843b58b9a146a10ec5a30b9a0872113c227076906062e68180836306c427a43d789460f5a106c4a304190856251821483a7128c28341d1836207420d0c1b10341032e0d880ca833b06c4251819d03a506f60ce81b1094606f2105c19d0362128c1058e9a842706740d882131ba107b60d8819d03d900d60d8819d006907e60d8819d03f104560d8819d022913f600584fc89db089c276428d844e0a32279c22709e50f7e11383de87a7089c1e9451f8b46147a28ec5a30a39087e2e6821e844b173477b82248c13168c79746078b463cc2156c6610cca05820e6c1cd055a2c4a302c2ed07890dae1b58b0e87c70f8c6c78d968bef2a045438b228beb1f943f081668b5f21dc2d745f189222f5424645ef960e03240974357961212a45e18356873739fc1cd8e808bdb29a45358494864f26d419345e596220d84023833a8bc30c5c18e815e8bb333943678ce28bab06740d88035083a0baa2e9c35d06be2c822e8c9d71351173e45189b1133d0d8e1b18e731caa397a2e5c8951136058227dc80f1615002e0d884fb0b9e35542d485cb0015173e0e8800a8b5308146a045a39e4a281c79341b19a0e168c6838d090b5206c458545a982da2c222d1cb15069a3422113cab51f1906762d1819d0bd2089a2d1cb090b4606742f582268b472c4411380510339128e2518b130b4616a458845cd9df6108477c45cb8342032a2e4c41d1a8515f6589863712fe0e1a151c2a30afa0592172c2e507aa131a2e3c05b13be2c1a2e2c05d0b8700fc24045998d92178c2cc85c1975e1a5a2dfcb13039a0c9e31c83268b7b2ec416e428f95220a3a2ddc87b1475154654d84d786022c52210c4d71396108458844d793922c4a258c0430901121e243848a895b135c590436d8f3a059a139c36d066506d62a88272832b2c2c2568bc1096104560ca8115036916e672f8e7285472c4c04883d9054508166b382051ad116de76883eb1da5011658481650a5e01140f345a18b420d5a2dacf3f1ea516ce6b387b31ad104860908166860f3b441838ed28b632a4453a45af90a612922d6c09f018116ae6b387ab1ad116a670d82ad1c39128e70d81cd1c39128625184a0890f2e9c24345a78c022c1a2d2c2b902c1120e7648ede8113022424145a39c360b6470e45a1950a2a3c59144a189422c822cfcd971b59))) (q (q (ReplayFast.packedGroup 6 0xcea37cc6530dbd115e02d80c508ad162e501858a8c371cf430d43838df21c3c15c41638442058a131c38304c517562ea815e8ef70004329400d808200321e3c0ab0c9d02de583833d13ae04bc12a877b016e0f1a3e4c80f16150a762ef829d0ad91b1638986c48f8726c445089a88c832b445658b228a2f190428b436b90560dac5e981a88e0f1c1c51247bd87ba0dda3dbc8530c451ed6588841706691ebe3278b0681e303c407683348ab70d0c2ad47a5962e0dec38e43b796162b4c1db47679b6e1d9c6dc42678e26099a2d0c8730f490026416800885432c2415085a08f5b0e1420b85748c37226430d47a594a628c23d1c87111fe2392128c38504a11e8658785d90e151e7e56c8b228f3b1c4452a83e48f372c3c576873d092913fe1c284fe8a7f27dc29f47998406125224cca530931044e08986988f2f26d434a47938bfe06422cbc6390b2d1e463b381648e572a2444c8a7e8417243c10544f5962a2174395415389ea054a3a6c6bf13b626a2240cdb71b8100de01b8480837b06f41bb470d91421d3438645fd8cce177434a457b8bfa15ea193c857064d1d8647f81668bab092c1c844ef89de0aca2a3c5050ba514462a18547164107b61a98ad308fd05563b0815503d90f9e3b081550ba90dde1bb83e689fb0ddc28842bf86ee0afa0dec1550ec206f2109c1550ec2084a01ac155006904560aa811485d71d8417542f78ec213f2005c7610016362c6d0429785ee0a5a159c2f705651e3e1bb8e9e8f131d846c447838ec2361a393c3771d4110863938b11084211ba393c9c50bd61a522cbc9c50b2d082e455820a8ab7278c1c7c5fd11c50a1e58b85430ab612d2131c38f04c60a1a240c0530901112e58b84b516de112a210c4210e4d1e063888a4307c91dfe10184448efb26d45768669133d010e02180df00191bee02186fa841726d457686690ba106763b0837702aa06741f3876d041505fe0bf86168ef701cc03380be8ac308a42b0411d823e04723b7cb1109e20cca3b6c4411cd50bde17b8b0c8ed31a645d2869c8ecf091458647658d2212520b1c16902c51d8e589890f136a12323b0cd7d040635fa1f1cda51b620f8a3afcb170a960dec225475b962e0e142b4871a856f2c5c2c9837b056d1cc658781a90e621d6a38dcb170e3612ea3aec14902551d6e4158b068eb301241b083368eab0124197474f8cbe3d5a3a0c8a7115a058239fcb1708b61ce658b856905551cd602883348e63185c0d444db883e136a396c749081d1cae58a8a4108a9064e58a82d7032515de0d985768e530f341eb45e9962a0b5c39440518bd2014458447298a9611f2393c0510d291c9616b846e8ceb199c4568674843b0fd410e41578bfe23a20a7c14f02ae1922343cdb7048236e20acc2451b1e36e46cb868682a305440ac86488e3319a438c44a582c219ec25247238ad20ff20fcc1f902ab328c652818c829b05340aa86488407080c58742c18ad20b02390c9b10222131238fc68b1ced0e1e58989c50c720e1a38ec54b08b60adc5b784b48e372e541b445d98f721eec0b041f983f204542ec8cce85bb2c4c4d882dc8e33205c0d4471794f62fac53c402f809200bc0f142b98ea20ae21f2ca3517be28da015c03100560ce2032c3e512f20192386c5ff0cce15ea385cb0f10221112382ce7f06fe3a02363c1d71b8237520f0ce7f0d8e3a0202fcb090092078402f802f02550b961b982e48aa30f145c383c685cb099417283cb014205921a4c6030692238a28fc16908fd01be1d8806f0771075e28f81d687af147c1eb41ef8a3e07ba281c51f0a0506ee28f81ba833b147c0ce41bd8a3e06f2105c51f04150196032816489ef154427b8b108e070b8424747018836137426a46ff87960f2419e887d11d91bee06f805b090104764ef811c892f152424b46f7849609c237ac08102c91bce37e861487f30fe475e43018602282c503847e8bf717ec36b45f58bea2c2a378ce7f12123a02377cdc31b1e0ef2226c4e709ba1132376c8ad0bfe238a273c4e70aa22c42375ca2f17e628c2374c9b1112e0c12373c5f912122392313cf5f1ec2295431344a989522e9c22f416d82da2c2a0a9c1531625140611980810459127e280849e8cab2c540c984dd0127024c23e41538caa054a27acb1312ce13d201cc09f00711b865418aa914fd1b7e45581c689ef0c0427b8b1515162c2236dc0ab086a0f1228fcde30d123782065c51f01961b646ae40cb819635d236ccd671ad22dac6aa43779d2e3a541bb89191625189e7af86271ec11b5e332857a8dab2c54384885f0da71134368cbf306411b3e45089f715622a2453f458d8366163224dcb1509362f5c23342038f7a2c2a0ffc20303fe2c82366ca7d179629ca365cb07086a00b2364cb1108220b5c02c466f962626dc2464607822219ba27fc3730d4a19bc589429992de0a6227ac85d09e9061e5648186894713fc6d28db087ef06a43484225831a12520e2cb07038a10d41b383f6841b089425141d783ae08320e8c1d11ae9147e0658d768947181c28f42178c0e3d1210ac2150946085c73446b9842a3992345c2151cc506b62f481ac8d13208458545c58f7a1cf440784948b5b039435c456f81ae034c45a868a803f007c2d6412382462c2a124cb0d0ade028c1248075079116be1c286888b1b03142e2458b912a) (ReplayFast.packedGroup 6 0x24e049847e89b3243c32c44bd961612f43dc87bb162a2bb455880a6897b2c54585880f0c720eda243c2bf0a2511e626c835f04b9119e0bb8164889b069429781fa888716340af43598c620eda027c5630886013a10cc9f9043102d656980b485532c542a0846709ea0aa21a5c5d3069611ba038c071162d02d658a8a990da9029e35f853e80e31cf40388313064a2c2c5888279101e2c344198677014e1ee43dd8aed047206a2053caed08a101c639e850906b22c1c030843d016a029c3488b0b101e1134101871d161a2d840bb8569096e20cc055812b031a1a8c03889b502ca0524215444d86b22c1c03080a70d222c2c4078225096e2c321acc73d014e1a44585880f04ed094e5428a7e81532c342b480a904a61a8c0bb83218fb6059211cc2fb01f61c8435a856c83eb1b4422641298472174a057c9df0e8203ea053cb0b039a029c503845b162a2b4c3848a8b0641029e58581cd014e142458581cd106a04a41018527097a02bc1c58479090e1352094c677101e1e6a053c8370f6206fc0db80a70496149a053cb07087a018439e880f03ea06641ac80a7025206343cd4359837e073428484870e0202741ac47b18a1213545bc8b1104f220cc5864359962226c41ac41f58f6207d241bcb0b106b2c545458ad30e121b4a0e3c741038d20a657689db0cee114407d87b90d7d09e631c8278890f06fc414435996220d6444b88f9090e2c42182c9b111420c12419cb0700c20a9c41746b195da1ac22dfcad30b7d20c657686bf13511ac645586b08def203c2ec8494835f13940d740bb8ad21bda05ac0b501760d6201ccb07026e00e2417cb07087a0f1a380c2cd0e0220a60db815e904f2c1c0648b07054e02ac411c4350c21114624a8bbb08a1073e4088669092902ce05981ce904337040f7440d832e10323eac4f709e220043ea4819940e29ca40ac33d13411f6633287d8860327141804045803201121c3cbed070d011600b801b00890f861f08e568f1f2fbc3c781108f9f1f3c53945fd90fa28d2180c5fd022101e603c83008f632efc22847ad86361eb2183c0e3060d169e386811084b7096c3d881da87ff0ab4385420f8b4e0ffa0f4c20f03d113a642984e8900b080c25d48038fe21fbc0e547d3870a1f4a2eec5dd0a9d1ff62ff86d68fcf21f443d86da8fa710d432342e98cee0ba208ecb071056277c08e44978d7239da043c223010d0a1614284968f530cfc2ea459d92d616722d2c5790b4918d631a88048c8f15a43234623961a15a411087d2810b02140b244818cfe19f4329854f0433215c31141f783ee08620acc15909011e9e3d387a916451f664e285dd0c7d1c9e08a821a8ddf3a343c445b3854a16ca32cc9d70dd116ce29e865285bb02ac098420793620b745d98492800f081c00341599b4a2c342d981590ddd15ee33488b511661e82281c7e71acd018e301887d00c50e0e06987d8852f28143dc8382842b226c32c857a837706ec10a41d38a06074a107c297041d07de14b81f689fb1c9c27e47898e4e3ad20e8c1d10f11032e065878883df376c0f747839ae61e0a2b8c57116191d363a68b14816f277c05b46ff85b21bfa3acc7fd161d0dae1b58b0e8e471d64588402f805e2c2238ec7231619136e26d8b108d131c7458b42c185822c5a2fdc7470bf516b607485ac803f007400f42898d120a220b1c46302c50036062800c8b2f165c58941ad82da06b22d1c89b0b450bb61b882ec87af200c1eb447588ea2c522e8c9b10ba1166e2f9859a901b271431f85dd0bb1070602b81490381202e57687f2863b1a2424a41a3863a068a37dc22104461782139caed0dbd012602482728427084c1eb41a383461bea404caed115629ca004cadb001110862108338900f213c249455b8e362c52203c87b0ab50fee20383fa8cc7198c33381608d57275c355474d962e152c225874d08fd20164b584929007363c109474d82d208aa32ec9b50cba1d32400c9f7162907960f28b3503c51ffe12a81308ffb196c1b546158a5e1852175c67d0d7d0566175800502b208223fdcce50292338a239c47316291f6606c87d888e711f45ae84728ff326ac4e789a68fbf2c1c05583c70c060f14308887d02fa097c474479190220ab43b2440d85e2103225ccb17070a1c6a25bc7df160d0e5e2ff82f080773d7c7b0803b097212dc1cb464f8c9e2c1a1e3c3c7160d0906024876e833f09043c84163833e058a336c2a70251193e05582a70c9d16ce6d28dc10dde16cc33643cd87ae0f341f4cdb71b7219b4122824107d11fde57687f591561faa10bc2171ead11de028869488eb11d45ca84768ec316ac1cd46f19cfe3a0437887608b6716cc175478f82061a52089c1130d29183e43e855088831e3c220860e8fe726c4450899e87d737640f7406587d60192302c56502be092c30247ed9ae21e0a3f5ca7717ea29ca3f3c2af1ad11f86744878e8fbf0a9c0e447dd9362194c0e5464b8f6a192c19a47db80d601d416c47d98cc6181a3eaca7917a229f23e9c17b07f91f461b383c5039f21f40e747cf860229da201c2eb07790de6132837887bb3b4476985b700c90ace20182b286ef0f740f083768f9b17dc53d406592fe01921f7ce890f1e3ac21e7c97f07dd0de61e783cb05c60de20ebcdd503ad1c3e3878b108f970b9c24743fb87f60cd2387c46f1676)) (q (ReplayFast.packedGroup 6 0xf2e55a87f480eb22842c3406b80d601d41e541af867e06ba2c0c2cb0b0120de45b83130fd52026173853a90030aec25d8b1312321ba23fec251162d043e08788ec8e772ac405346ab962e159c15d433b86b60cea234c8ab0e75115622a8bc508d1161e4d08bf1133d154e33d86aa89cf139c2c3855316211f9655788088ebb1d245588a72823b180408e44a5960e01543ae446f95221292200cb1105ae11bc3908400842b1d4c10a45299622107c025852884cf1ee450282668fbb2bb445587548faf22d40c847d59616203c1ac47cb815a02ac107cb07105619dc10741418e82275c471413f827e05043eb45cb82c2172c28b47c99ad2359c6db8db90ece1f9415742f596221394189872283b32c3c39e82f4823f047c0ec811b02cd0cee168833a84ff229c13f43d186e609941e847b7905606640e48b0c8ed30b343e5474b82221f72258c1b3063e12c226bc49d1e9507d626b81f488a3280c22844a591421cf4576855886532c3c10187c906510bfe0b088750949075610181d482570bfc095455580aa03fa1bac55506ea0bca39dcaed0ad51cd61bd8b12857b22ac15e473389ee156453f84dd100115b65578a7286831cec2b642d585de10f41e8412b962a05941a082d480e71d2403940f38e6601ca076c0ed01e60ec2034cb070ad202ac1538367025601a40b241fb854e01840fd472b962a137c17f466f8c5a1da232ec05116210f9e584816b03fa07920aac3e702aa2c2231ac66f039a0cd20e8cb1106261cd20d0c1d11ace032c0d08d431a822da46b44427962626dc213434b86260d2a2d2c0d50b49029e57680a68903243c240458d921e197205dc0bb162d0ffe1ff8b0e8af72fac2bd440781a6101a0cbc0d3032d01c64878070839f073c58745178e8e1ff20d7c313035d108e27287d4850b108c14244cb8c6a2c4a004cab70011114648887b685772c5c15d84ba82330464587438187021d2a044c0c30111030604880c087230e241c842258d220892194c451161d025e194858c8043244c28b401b8036005c04b401d8042007404b440189ee156216ec2dd160d0cb6557872a840f081c589432b906e0cb420284010656132c29c4837961e10142008aed0e9220dc5858527039d20de57688b7140e15aa324c54102ce21cc32441dd83ba2c2241ac065092520a6587880f0a4e125237bcb0f0e7a1bda3e0c6f7161d0aa654582a88daf2c3c2b986f688e71f143e0876880db01d4036822e85ab0b54239426384c6239a2f3cb09102e179c22c4197914a065c36b4407955e101a3edc4e5066d1ec602383328eab19dc4ef80fa8d2f2abc3498808823306a45e981188ab3156453b45e390221a5c34c85e30c6615023a5c08d010d1c96583843d02551c8658884dd0e4916c639e85b08e3b2474355435986b22c2a008c0150022092c2b483c489af2a7426b4701867a10d44d046d5961e196c38545998e962c3a039c9f700e5090658883610481129e4dd8598879321f443d83c8827b2c1c09e8431025d089e25382268da305e430846b5867a275c1e5427f93ae09fa0c0cedd03011ab60cd84fb089d0ad615a87d08cdb066c1d846598b5a059a325cb1505ae195230ecb070cd6057c02d80fe88430974210451f9622139400b80190ea9110e30188e2813710bc2214089813602221a7c51f1629090e037834e803f007c11d82431641183638982fa8bab209441681da8ba72c1c58680ab054e0ff430845a58e261692054c0a9162d1746348844a8ac715a4306455997ee29d21c8c46b072101ce558871680d301cc03483ca8a27281c55886cc845b1c5411644f5803a005c05082650795131631c89b50d3112f64eb88ab10f6238a060c3d9014204dc06044478f76111a23fc19b011a17c2109cda5042511e658380a50cd907960f28b0884132c4c48b8558812f082420e8b088107025c041822e87fb2c340bb83fc86ab2c44208860a86470dbc295427984ca0eca11cc3cb067a238a04ac07f012a08ba11ac61d162106fe4d986ac836f15dc27284d4808301041898b11161606dc58b845b016906de020831316160c94588827915da22dc4d881b7098a20cc58640b5816a2c520dbc041064a0c4c5888b0b04f2203c191832915da246448a89170ae62c3441985390cee0fdc37b80d5047102a62b382708083010458b4071912e1742020caed08fe010458587b900e211fc5868203097a164c3ad4071936a19a42ca85db0bb222cc3034041808220cc5864041815211fc10184bd08b62bb40388509036e246433b83851616203c3dc87bb161a06fc588847909ba1cf412e84d50d7e0d741b0835b0b12160c298864b07ee01040cc824b02f608d20dfc9b105f613120dbc47f040612f422d8aed00e22c2c40787b90f7614bc58686770a4e164c2c181b705f61c8439d8512836f2c4423c84dd0e7a097441481a906ba0d841ad81990ad208d40bb822901461f6c11940a9836e06fc125856309ea2c4403884bd09ba09741ad836106aa06dc0df847f0406116c57686771616203c0d48199015211fc1aa8b0b0f76174c25e847f1616116c2c985268ba7203c41440a9815217522b1c833161914be58685890ac6201227ac1b7037e092c1aa847f097a2bb427a851310662c32289c45b0cee06a458587b90f7608e42c9852689eb203c585447f95da205c334873d0929) (ReplayFast.packedGroup 6 0x2c544fb82a88d1718e402840bf817e2c4a336c7850f162bb433481188cbb22ac55783030e7105760ae879e87732c4c465841105ae19b434a424184820ee2321c8cd0c7d17b655782f114fd16664dd88a10f5912560c68494895f228432141b3863606ca129c73d04a502fe588841105ae01bc18e86c9017e1c3a037c2d70a9601ba120cb11162a13c4589854b05ae090403780cc811b2c4c20f808d04e90d8e24b8362886f397c21b4323955e1972086cb1508b62c4426e831b0645042e086810a88ef129403444378a1611da1d8c4af16410d560cf822e869f2abc347434d802626941c28b1680a3012c0288442866f118c1a7410b82161a7218ecb1305ae152c1dc42fd863a0772156c799058109d658982d70a960ec20d9c8b7155e29ca06bc7fb07d103560c6879a80531f6c588402784062132012c4f109ee09d4588402381aa035c1564015962e2c2c58781b316120d342cc836b161a2c542f68b1109ba116c0138025004600a40b7868b0a960cdc1aa860b0c9617a421b84eb018e0bf433487a1002a229c40a468b82de2c2c1a68b130b3206cc5848b17162a1d9c22d85930d151d9e58786690f42245421d443786aa182c344801309d610da343c7bd0d0e1d9c2cb468b961a2c3c40787fd0cd21e621a6caed161d00561a680148bdb2c2c0d98b090d1605bc2f647a58b261e922f6cb0f101e0a3c3ea86930f7617b23eac2f1051d1a2e5768b0e86c71bbc1b1868a8f0724543d0476d960e10d41e346e9867a10d4374436b961e19dc1b54705833208ca029cb07018a014a357cb0909be0f9a25ecaaf0979191619e89df13ae19141b3466f902219ba354c54b089516c622d82aa87b72c1c21a87fe86472c4458a8b130a9610442d841e39cc20f6a03fc411064501f603f807d03c50cee19d8b108a07055420186af0a05055e55c81568b2f1c14354441d83f210746a142d581560b52259cd550b2d11de377868b0eda39ca016cb07015600b211fcb1109ba1c8419b84eb08ed0726583805d039106d611f84b303691b66588835b05a60ce20c9c16d0e122c542a581928d9b06641fb4555960e04e42aa465d86861b322f5c5eb0cb907e60fc87ed0f061b6410d4789961e1d241b545a98fda16a408a4613960e0a9c309439f85f6190a12dc9690f4e096a1a3c221068d0e3e0698741071d0ab61568817073d0eee1dd83e28ed30a5411d809f04651d1e587874706d51ae62c9869101f51aae19e89d705c9122e42f89b1091503362f480930199047658386770239045608a87ed0f061b6439345978d3635743c1841d1a861c9a1c3cb1310be2b4c1c3859685ef0bdc35541bb80160eec25183e303751a2e747878889fb3a3c27e450b8d7239e21dec68b0a1507be6e181ee83af370c0eb41a183423672065c0cb1b350eee0658d9c8017032c005415582aa0ef20fcc1f9077506c60fc81b0822b04541dd434b86962c420fac1f516290b8607082e085ff1d0417f45a581c2169216fc2df161d09461288b16896b2144587436f86de12d232bc30f0ed115ee5678656865b27dc196438b8af62c3a1b4cb170ad2088c1c583688f5f0da458b4451913e1142203c0d5080d065e06b81968433244410c45179136145a07bc0e501ed047608e8b068f5b276c33d89a885d3225c4d8811105d11e5e3a487588dbb164c3d646ab89461aaa0ddc3eb03751aae3cb81ba8d4b1d241e5469b822a06c21b8c371101118461788a728a031afc53f44f9960e032421a8b0d0ad202ac27c85010c21005600a81648c8726ec334858688732c1c1538438895312a4584441b9726194420d435789ba1954321425786ae042c12b45b1962a2c4458982d706f6090a135c8b704d616c4588465196220b5c26d44fb962614a427d8b0888f32c1c030847887ab0f5458944b787ce09521eac3d50ca112d6209884285672c1c03084b6844f089c159412d870a209a029cb0702ca0954029812c826b2c3405582a707fa216c12a813502c90b4650387fc84f32c4c1b98278810b2c2416884e501090b7e33b82de88b30134025845888831aac58b410f821e238a033c4410fc100c658b83850b2612d200ac03100ce04b2009c6a5162d003e00a800f00262c5c19f883c8aaf17643ea425f84be098455c85f90aad17d6334863e8b83170434d42bb8ae20aea0f0cce519c61abc36e81e081ef03dc2fa46ab88ca1aaa1a3cb0d0ace0d1a09ac055026917ee45185fa883b355420e88488f2f0f8c1f544438cd21e5a1b4c369173209c221ccb070872110c3d74861867a277c3d7485d8ea6181a42cc56910b1216e58680a300d608ca42cc37306f11d0e3a48ab114fd1c0e00885368ddb1d2457686ce8a1b21ec55c86ec8a17142c286876d1ced0b962b282e4898f080c587866916162bb438542e78c022ae43a1857905c3277c43b874111c5004621e80ab05ce004205ec2e10e0602f4263421b83f2086a428caed039d10e603084390f5d1b6e1c286da909f19a4385415982b2075a426c70b16151a36487868c90972bb43ae48499aba1fb2423c1110dd1115622a8b14908b2bb435f82f10eb9123e18c848e84a3164c12846198c322c3a421c32b0ae92106588831f09b51b4e3698b14907f2c5c2c984b885bf2c3c41582de907b2c5c2c9853704a120ee5198bf7146120e655a88ab14ed1fd657189bf0b0d)))) (q (q (q (ReplayFast.packedGroup 6 0x9458481a500061abc26f8b1708b62c1c588805b00062c345848b170ad20124583802509a20814077813480b719a44d888ab15da2c3405582a7162e15a407d880b0d421c0443086450d6a0e341e2805b00aa059429b806d016207c426a410796222bb41ec832c82072c543768b1081ef2c5c1b9828080d314dc39f4049804a2c1c58b8003086a03242c98385161a0b74153810709f215d2002c73d152217b2001cb17000600143588b14800b2c343348811004a069c58984c515da0712001c0050cd220440ee8b1502062bb41b98005161a1f2c2b481dd162a0a945848ab90cd22044012870b0efe1eec3d7874106a6077c001878b0f0a0462001c0f7037a099400180490a2e172c03488f10a9e2154319865882072c4c4da84c50bea14f45768b0d0f9615a433488110e1616bc3bf87a10f76077c08188ad0e8e06a43988b07033207cc380847680932c4427280f7037a0e541cc804904c901a658a82a50e822c343e58ab90cda03dc58a82a50e822ae433488111376145c2bd826f0b9623cc45f88b90a9e21dc22a806911c5077e586817707fa1cc41738b0683bb00943348811161a069c58984c515da071601288110cd22c340d38b130f9615a422d870b0b5e1dfc3dc87bb0a4e20fc3a086b9015e0cf43228b0701460a9c1fe84a502c9069e22d83730a961cfc2e8877e83471fec08283e880d32774360404181460592019c0b10a6d00163348811004a00143978041162600cc58b8025000a010458983730cd220443388aed162e18640d1403395da2c5c1b98b0d0ad218643cc80330f5d00165768b09162e19a4408802500d22c5c334870b161a15a43dd87b90406204401282fb09fe1ebc1a981a70cd21c2c1018025162e2c342b487b90f760bec27f87af06a626ec58481a5102216c41d78b15038a068c13b85fb094e157c2bc854f0a82215424d84e70b5a1f141a8826f000a17ac30a41c5962a1eec23985e30b82177424d41a7962618e4406830109d101a61c5812d09fe01a40d182f5098a2c4a0d1cb0d160e01a421e82a701561292019cb0d0ad20dcc5838061087a158c0ef83fd0c260d141ca839906f200cc28d41638bb212d2034cb0d160e018421e8068825304a4114412d8e922bb41b54025804a2bb43cb4025825a2c4c58b8b0d0ad20094159818d15da1d24558802707161fac18182ab162904b6096867715da1e22051c0a300d608c20a5c33d086603ea096c025161a20cc40882b3031a2c5c58380ab054e10f40308aed098a1294034838b09fd01a6583856900d20ff41018444820b33943718ce282030e141b987dd16250096012873d161a040458981050d222abc09686650cc222ac308412d8d2204b458a873d101e165a096c9f703d5041658b810116260dcc012873d161a15a40a587e482030094080812d0cb60412096cb0d160e02ac1538b170d2216bc012873d101e15a4455854d0cd204c44da82030d46125c380862307fa01ac204842503890416348873d101e0fdc3b2878b0f721eec1a183230ce60bc2080cb170cd20094557873d15da22ac18185af1051009657680250d4a2c52012caed1022009458686690e92165a032c0fb0cfe211a012caed00ca2c445898899069e009410a82e8804b01945888899155e2c4c4e2863910222c5c0b18385161a15a458382a701561f9c21a87d30cda09ec47488f7004a26344c984c50bea129445c8834804b2c1c21a80ab054e2c242b4812d0bde0414080816b03fa079c0ee81a70049058e5898b17161a15a457685af026b125c098c7b90ea212d2032caed0c0e2abc5848b0d00ca1e5c098409985e60264145828882630b5c58b854b070a13c40b18569160e0a9c05584350fa6068c27a81310cda19a409a8827038a099421686c9094a00040cb866f081904d605582a70ad20ff4041816b04461474244406591561e5c1a78b13162e181c1c28aaf161213c45868569160e1f9c3e9866d11c623a409a806482632c1c21a80ab054e0e142b486fb062e0ff442d842d03890196583843501560a9c589863910220cac33489b5098a110c02889dd131a164425288c300ca124c24681cd15a22b2c19c83fb0b1e1b94098413591562c24025832b070a2abc278856901561f9c064843503460d9c09a82030a6e0bf44ef82390cee0e3c34742fd96120f6c21c83e702d6264c0d382fc8c0f2c5c586856915da22ac1a788110b5e19a424b8b130e92165e3cc865c892f19a440888ab15da1f744da849701f62c1c38082030c8a0a9c055885b07fa059402a84a50c9e13122a6c73d0d2e1e6a011c639136a008c3034497896a1df43a98110891739ac24b863c87b32c4454487530ea222ac57681110e96211c24589fd11b615321d7c0a307b20b6211cc04b09e20b343da404980922c420dec3c9047103de13088e9067a183a077c1630495019e7308e7300cd03961f081bc81c736e407b8db68033038c07286f0802f005c00c859681db0ebc07680ef03cd18f637783e1086d122e2458b10843b2c4c754803d043918ae101818d0f3515ee4dc857a888f18f43158446837f2bb44098a87037d1eb62cb87bc835f115c0d7479f9622012c20f82d70a522e043b741878fc6061a3b3c631122617c2038caed0ca601c234acaed0b191a3e08887c28b5335742d443b9919a0ee204dc381013512be57684ae8553) (ReplayFast.packedGroup 6 0x65632f8f5882f73b2c77041779d9214620b6cec91dc1002e00584a2826b3e8c276412f9f4613ca096cfa309dd041e16c81bc8207259412d4101885e09aa07ec4dd03e901be0378b1281f31d9c58940f58e322c3a078c0dd05c103be06c85a48163160c05840d582622c3a05ec12d161d02de3d28b16816b1da458640a7868e2c32051c30f06e102861b1848a8123204c54685c280b72ac43a48a7a8043008457686a48043008402d8593162d016e02d8b07025901b607e812e80b7000c036805b070d01b658b8b110dba0082030c2610f1a23b202dc02106de2c32010c003095e008201cc677031a00e2010c02115da1a92010cb0d0142029c0018b17014600842c4858300b62c4c152806104e6000a030c2eb0901016e15380611622115c02583130a12107c30f833b0052016c165835f06ba05ec036844d03fe02441f6801e8043028c0538003162e02845888aed035e0e0458980210006029c58b80a3162202840d783811626030c0b88aed08f20cf415286bf090203ea053cb070259028e584880f0e122a2c39e845f15da27dc1528ab10eee1d0c05382eb0f7615fa050cb1101422c4c3588b09162e2c3405184570c46016a051c2a500062c1c57688ab0a0e101c33d40a1800614f457682a50df1023e19b8b1480430084098858c811326d42fa4055962e0dec354404995da19a44088753032e1e2c0d4404596220b5c420404191ca2f9c4744025960e02840a1812e8007000c58a86b10089000e58b802508b6010400180490202149a024c0030cee0114407879a8083000c01280450d222c340208025162e000c2c987dc80832c4c39f873d0651000e0248b17004a116c0208045101e000c583845701122c342b482a701560154311824b049a1cf4576862b0a4e14e43cc855500020c6405e86930ca61bf415c84c10e2a0d52044c02500822c5c0018b0708ae012422d8691161a15a415380ab00aa188c12580ef162e000c0208025160e115c0248b0d00aa188c125883301560a9c2b4845b011e080c3dc87bb07fa1d040448001063202f432986b9067a028a044cb0707fa2c5c22b8623049613740af866b0112174c2aa833d02ca1ae4169865310ee1344557825d06ca23b2047cb17000601040128b0708ae012458680550c46092c22d80ab054e15a42c185890d221b7426e8045101e18dc05b83530a8614b41fe8233011e000418c80bd059a02d439b86fd044a13042aa819e816b04440b086530c62072c0ca84eb0169023e1258b0701560a9c0af866b010e02242aa813d0336023c0b2819502da0b4c11e83b108e902de0128003162e0114407804100922c1c586845708b6188c12580ab054e15a426e836904b2057c05e82cd091e195412e887d04aa2abc45580d5016e0d2407f40ef8a7a03bc10187b90f760ff43a086530d720cf432280a281df00940208b1700062c1c022853d0e12115c311824b01560a9c2b4880f0c6e0edc1ac84c10dae066c2a78161031a021c162855504b2057c38a80bd06a9028e0518860816b01640cf4055960e115c26e845b16260dcc20f82d700d20c7413a83190a760efc078860b01f20b72024cb17004a0124586856901ee2c4c02a8b17004a116c0228aed020d015658b802508b601245868045101e000c07a800595da18dc0024049804a2c5c0228691161a01540248b130e7e1cf41944055962e00942c9800300821a4458688970ad22c1c15380ab08ae015458980b504061ee41fe80650c460cf4430824b06ce028a05ac0450d22203c31b80048147028c3144055961a009458b845b00060104583845701560a9c0228569101e0dcc20f82d70326152c39f8069091e080c0008319017a01540228b170d2200942c9873f040618dc58380ab054e15a4407800309821d2c39b82250aaa067c11780c108cd01561d18275077e066c32784ab00aa0a8c0cf8177045d01060818677162e01145888041016a2c4c1b98b0d0ad2203c01280ef0f3501060818041161a2c440228025162e15a407b8b1308b6203c44b86771362277c1a685270f35041e4d88677112e277c1a685a310521cdc1744103808a040c586800300822c5c588802508b603d457680451622203c31b800482071ac458a40f5960e02ac1538b170ad20094101852704a22004311824b0b8e2182020cb0d1622011458b8025008203d42c986910cee225c3aa8b130b8a1cfa07ac6b11629010602280f500822c4c5888025161a011440786910e7e080c31b800481eb1ac458a4041961a2c1c05582a7162e00942c98b11112e1a442b4800301ea080c3dc83fd00ca188c19e88610b8e01541258645008103d658880450d2218dc407800481df2c5454c8709101e080c3dc87bb0f5e0bec1a986d310aa17642b983410bbe1de43b54005912e1e6c33e800481db2b942bd40b189c60a12022c12d008901b628481a5013605ec0fd40498d22164c44b8754808b00945848b1700062c1c5868623054e01245898381008a2c5403684570dda016a036c02500062c5c5838623161a0a9c0248b130702040c022cb1306e62c1c58481a509be1abc2a583d5096e18741678279008a08042aa80f501d9016e1c0841f04b216040af404980b62c540018b0d160e2c5c2b48623009200940838457049604d202dc003161a2c2458b856900922c1c012805b08ae03bc09a405b8092)) (q (ReplayFast.packedGroup 6 0x2c3402a81bb161e00d4589866915da1ee43dd86bf0ab2068c31c881100a20c4408d8b1509e21b6434a8b07162e1e6411c8569004906ee58787bb15da00d44eb81310a1a0bc202acb0f102219a43b28054817f016c2788811017e1a2c19a4055961e2bb401a8aaf1156082c02a8b1282ef01bc11440bf8e6a02fa08dcb0f15da1a9208bc811034607c2085cb1312ce201a074c10b11ca045c08d40558fd6206402a4035962e32e45878003035e06c41dd8da5161a2bb4334874915623af4408805b0efe15a46e580bd071612d408c873103760fac5838ccf10961fac40c84ff0f7606640558a03162a3cdc25d82f10e0a363c155808116263a9c04489b5098a20342ed87011cae006c01a885b06ce0ef40fc81e3086e00940b281771dce05241da80e8847319a43ae802705a108362c38075136a13ac12040e5841a0392119c9d70a1903ae33380ea846322dc39941ff8a42087c0ff414d8f3a05340b341ff8e9e04d40ff812d044b07dc57781e880ab015458a421589d614d20f9c4bd03e61c741cb41f38ade04c43a2855281cb085458a8f3701c9067e23083890cad060658a8ad3055105de0f983f902ed03a675380671d8a05b410f80e5044a03a40c040e5832a067c09a80e503d1084e313821280cf39ac033422f845a1e52112cea71626182418381819cd6060210ec71714ee22d417841a594921212072c12d03fe069414f8f4b0b690076735805b1972039400e87bc842f25a44b286810f99079e56781e681eb2c3c39e80f4842b085c292813503d204b418581fe842707fc096420589661a6c2d441a59eda0692097cf6b025d08067b5828c83ff3dac0d241fd8852109a0fdcf3f099107e6730850a826b3dcc09a417789fa05da0fac2bf02ed07ce27e851483e30ee402d414f829e2c3a0a1c143160d04162f8810483cf2b8c0f34061951e01820f7c3eb05ee066a0eec60303b907ae33d89d70e8226720f3c9bf150e114a0efcb0f0e922bb42d784b5079611940ea41dd8aca1aac1728265087a193447140b5816a128203ac9bb00e9054e58989b5121e19a4089815283b7175c2f987d6805b2c4c5698915064d00963ac8435102202ac33484c508121b343518731004a00b437a41a380b62714321419d95022aa428040e59cd60f5c34380e4831f198c07541058c6a1242075c5db0b29022e58681790106022c117401d803a1d8202dcb0b161e204402d866915da1dfa00dcccf01d635546a18b091972006c082818e8037350c6678cb91aaa03ac00d83cc81cf2c3c10187490969038e75e803d0905035e75e821c80b7016c58b40359b4a32e46a181f91b2e36b45868b090d8e0564071803501ce035a0aaccb903f2365c6d6882103de068c0aa401b999e2c1c00d819c80b7016c5768b0e83af2c4c0ed81d6831f1ca43e483d6829f22642b587490a2e0d3c0a78a030f760ffa06cc70d11320e0c0a782f10726063a02dcb1100b62c2c58787d903be2c445858b0d161e016c3ec81dd0ad212e441f8749029e036406e87bb0f21077e334870b0f421eec07041dd96222c543768b0e83af1904246405b961a016c58981dd03ae2c3a0eec73f1629075e3768b10839715142ae87ae838b18b4148405b961e2c4c588805b162a1cb450387391619016e544805a81c3038448a869e80b727dc02d41c1960e276c22441b395da16ba08acec5002e0fba071c1151b2e32e46d686c703ae038c0d9400b8196002a0a8c6690fe5053e178840e829b05440a6814e8287050c0e0816482932c1c02b81490e49050e58381430d85053e439814f093103ae6aa8cb91612350c10d84030b9203aa0dece6b07d61c7c31e86ef0d8e038c1cd406780ce3ac20cec7fb042503ae65c84030b56055428180eb0759046e08d869c81cb39ac072819c83670eb40aa41818c1206042db837707e906be0d8841c834f2c4402586b68117022c13e406195c60182079ca8b01e506967b983d2826322ac2b641019ed60f7a03cc1a5162101c615b8b1480c326cc40e85c280930a5c1614005800a082c001404788a201c2010cb150a961892002cb1300c219dc00180051612008458a80470f3e012457681310b3101865868833008f000c25e866c800b008403c8005161a203c02386910c31011e58b8b13162a0dcc3444005800a20cc586400596262c5c1b98b171626000c4eb887b00422c5403c845b0a960014588841f09ba0b5c325831d00de090c06688b7008e146c1bf8060800b01e45868021162a2c4c39f8203101e001203ccb13162e0dcc0108b15162601e42378b11083e19dc576873d162e000c18e806f011a06bc08084f70ab222d445985d90b7901e639e807900422c545898b17000611bc588841f0366069c03741b38e7a01e458b8003034e2c3458b8b1308de2c4420f8aed0e7a008458a8003063a20cc0d74101962a2c4416b841f0a9604020d7cb1516220b5c20f854b10f62abc45589d711da20643998093019a0dfc3d841a795da22ac4eb86970d4d040608080cd034b011c1b0833282032c4416b8a0708c6147408084da80f3008458a8b1300f202dc586407996262c5c1bd841300422c542a5846f0e7a2bb458882d700de023403c8b11155e22ac39988190c4901e645b8405036617842ac80790d75067e2928197053e3d2a0cacf3f0329066e735850f07c20ef20cbc65f0a45) (ReplayFast.packedGroup 6 0x2c44407800d0d221864589841f011a0c4c58b8b070702064c39780d709ba182c13a806f0076116450886ad04061cfa06bc00d0d222c3c58a82a501a5001e58884e5065e04a400340d38e76034c06e867d0ded00360708b111626023458b80d707020cfc266800c81c302f458340d7961e203c0708b0f01ae2efc0468b1101462c4a070cb070a4e0b7a051cb17161e15a429384bb0a660174051853680bb2c3c02e80c50f6d035e587808d16261a2458a82a5101e035c2938b0e81af11143bd8b0f101e186439784e1092a06640e48538811b2c3c5768b0f011a1d2458981310d4a281c58a84c70e71023658980d7011a080c39f408d9622035c26e8b1305ae210420f8b1700de023422d8b0f0e7e088429b82590002008427d82a50ca6111206bcb17161e2ae45898b11162a0a9406b82030f7602fc3a080e1161e2c5415280d70f761d0458980d113ae08cc33d868481c31f2c2b487af01c21ac458740e181c22c1c1c080e306320c7c19f84d10a71038e1c08b111612139402585490ad2107c30f802905960e641d385770c8e1bfc21f843106fa049c06c8b2081c32c3c173836a81b3007c141808481af2c3c3348811088903465878005054a2c5c55c859301a21eec3a0836f160e0b9c08e40d1962e164c1b786d5160d033e119854f05fd032e3dc87bb03d50296588841700960c442b0406d810e029403640bf83962c5a059c0ab027900d633f867d0d2600d2050caed0d2e1b7a04ecaed051e1a4c405408f82ce0db412b40798aae058201dcb150a961894328851c803317941188078802f12cc6aa80bf07c607bc7358f4b07d63af479b8b151d4e2c4c245808f01b2395c2dc83ef002e006401d809c811f3b147538b131dce07d40bd83b5043e023c3a786090a4a3b4476985b7026a25fc1098224813b3af47538ee7014216e40fa809d076a07fa04ecebd1d4e2c4c241816d022a0f7204cc367064101fe318810480d704e409b812a80cf016c012831302ea18cc114823e80bf207c0f340558006275c43d810f01d218b43a0403d936a03aa00ec22d093a28d2001c003162d006e012875114e22172005c8ab15ce277407d40039616002c0018b0e80172c2c012800b1036006c3488593161e2c34334877f0e161ee401e873f1626007421d403d80162c3c3588b14803b26d448a818f0221006e586856900162c2c5588b0f01ce0e2c3348aed0a7e13fc2ad400b96162c3c408866900b60094005831300be2c4c5868569161213943a48aed0efe1cfc58a86ed0e46006c58580bc80372c1c21e805510b20204398400b80be2c4c1b98b0d0ad22c2c0128b0f0cd2204400586910b261dfc773873f162a3cd41858ea91d7a2c4c01e8cb90362363c06581af07c6372c0f78487076a0fac6aa8d4304362c245858da50b3e056424580e3043e065c58687cb102219a47358749017a1bb41fb86a30e62006c72b81990102019c7628609032a04bc0f4812d02023d9c2da81fb1e96135c06b82490f59002e012805f16262c342b4837316160a0458a8dcb161e1f2c40886690e922bb405e84b50dda077c08c82ad0efe1a8c58385271cae3d2c30b807f01023b9c79a8ea91d7a2c4c01e8cb90362363c06581af07c6002c0e98b0b161a36946a18ccf02aa066c24383b5162a0c2c2908e6b0b3e355410d8b0900b605640de801b01c6019c10f8ec50e9e18242da8f67020208040fb822701ae00740f087bc80bf2c2c587805f070a2464057405f961e19a44da8b0b0c7e10ac408805f0c722c342b4802500b62c2427280990d222e642c9877f088a09c43dd8353013a038448a806b028d0266585809901cd02be1c5877c813b1a4422287bb0f722c343bf856902c215e43a3810907ee1cc4583814b0332158c05580550292216c17186f481332c3c012805f161a2c2c3a4809d08b6009423289b50cd22c2c2158b0d162a06fc04c409d8ad2201425a409993ee2bb45588749102219a42b480bd02321cc4583882d0e2a158c18685fc80d70ea41d281d080bf2c2c31c89b5161a15a4012805b1612139455c8b0f0cd220443e5805101661a442c185930efe16bc222843b0f5e1ee43dd878f02220c040578741023a1cc435185ff0e021b34040806b020e0d9c1e28165074221f424e815706fe027418c84cf0fa2026402f409d878a009402d84e506720df404e80cf056a07f2059cb0f01ca2c2a03fc02508b61194236846b0ad2016c18d87d30db614ac03f80b901a202cc20a837481cb18e402d8b091022014458687cb0cd22ae44da8569004a13943a488ab15da06cc08e877f0e020d9c1e280e508da119426680b305f2062c398807d030503960d98b0d0ad212ea05fc205034100960128b0a811f087c072400993b2002202ac56901561a8a012cb0f02362c5458680251612023c3dc87bb00aa19a457686bf0e7a20443cc85130e71023e587802516122bb439e81ce80ab2c3c58980890bb6211201ac6c5108900965878749161e009402a80bf0f721eec08d8b1500b613c401a8b17161e2bb433486bf0b0e26d4589854b05ae023c5588845103205bc115820c822f2c4c29a822b16260b5c0bb870e817f2c3c57681ce80ab2c3c57681f30069009658b8b0f15da2c34334811b162a016c02a87b90f761afc2ac81bb0622009416b854b06f6104408b80bf02d62ac43e7402580b6))) (q (q (ReplayFast.packedGroup 6 0x29c2b3882b0496181411180c30031007e05b8b14803b2c3c57688b511660bac3e04007962e2c3c00e8007002602bc0038373162500761c28006802f159c3358221031a19ac0bf8118801b05742dd400995d60022003c0071619002e58a805904d202d423e4007962e2c3c05e8b0715da1d2400b80ab0ad210f4015800d000e002c00b8569161e001405e8b0701562c445768749121e00743348b0e803b04640cc882500ba20bc301801f1612012c00e8b15033e14dc30b8705010202bc583843d01920844052402b86ce00ac3348b0e8057046402e87030065007e587874915da04640cc8ab1101e099c3cd80350f7608b410e86bf108a1e543ab8190803b2bb4004890f15621d240398ad3054a27dc0df87eb106e13dc10b807f0d7d005e5878005001602f466784b3160e2ac45768749000e00346aa8dcb0d2e22ac23483cb107204645018da5033200745848d430e4e005c587800b0e922bb434b8026802f02ac2b48617003e1c146c780810b3e056401580fb002e0cf424e83c480572c1c0648822803f12f405086030ed9007608c8199161e203c3e0877f0bfe1e4c3ab80ab0ad208ba005cb1700762c3c05e8b0716221b74005856909ba2bb43a4800d11560074025801f008a1c6c3d784d109a601345f7802b0cd22c3a015c11901f61c040cc86170c8a0f1c42d807d02ca00ac23d802e809b2c3c05e800d160e2c4436e80ae808b2c3c3a482030969007e5878aed017a2c1c58886dd003e003200ecb0f15da007c584400b80762c3c05e8b071622003458a89f7162e1b742b481bf01562ac45768749115616cc07d800b02320cf44e78199104a0f14158887d008a007430b4045961e2bb4013403595da203c133803480772c3c105800c806b1dfc3bd853680672c1c21e80ab03321c1430b882f10b6020431d401f961e10ec33486750f05006658380ab03321b4430b4007961e00cc003874915da2ac400c879f162a0e2c3f54019800e2c3c5588aed0e922c2440780f3006a099c3cc879b162a1eec35f88190e71001e0038b070179001e0198b1106260064025802906be0d74006861f07560e741d482cb083e025c58b8381016214dc35e80bf0b12069c2e6801f052a0a0c003401980a62c245888b0f000a00344078b1703261cbc019838100761a443448b1515a6011410187f10032243c0388a07049e0cfc0b785d910ae08642d68985009901c60198b0f161200ec5888691177e028a029c0bd160d01165878b0900762efc58b8381006614cc022805d067d01165848b0f00761a445888bbf014600ca01dcb09162e0e045888033062600ec20d8085162900ee587800d1612203c58b83810e5e2c440198313008a080c029811900e2006401d8085161100ee58a803b09ba08d42a581750bd206e43d781ad0ae21dd43b885a106d9006658b80ab0ad2006416c4071808a080c019800d162e159c05483a105a9014e5878b09008a080c05f8b170a5e00cc1c08b110626107c0428b1500760b5c390868900720d742c18295069501362ce808e808b2c3c5848033101e2c5c1c08b110626138422281990072021401dcb11083e2c5426e803a80672c4420f800d161e01140258ab900662c3c0028ab9008a00345888b17009a1a445df868900f22c1c2b48071140e11b402988b704b204740b882e680a72c3c10780ad160e277c300882b162a2b4c55c8b110096187c01481cd073a1e8c2d683c9023e0102019c4690e922bb405e88ab140e27dc3498b0708462c5458b82d70a521dbc2a585e90126112c0638405014203ec19e80ab0ad21ce427a80530066154203cc00d009a1a443448b150a7a2c3c1528ad3162e2c4402284e500960e040388a0708d611b419f82590cd605bc25888410052058430181cd07520e7431881c30b5a204416085d9015a2ae45b786b5079204cc3d186e7024101c6026869116220114272800d0ba20ea430f8841063214e2026cb0f157201340068b0f00e219a45874071902211143bf87b90f761d0403c80d100e101e658b81c701f60cf42b480190c8d013658386770c021d1c07887a0808b2c3c584872f101e2ae40468b0f000a2ae4584872f008a1a443448b17162a0a94026817107021d0408e404d801a2c3c02286910d122c5429e8b17009a17640b7833f0a4d0136587800d008a1a443448b1716122c440c98b150a7a0a945698bbf101e1cbc20f844f00f224a40b788ad0f2603f419f8539009a0c64123408d88d21a5c3fb8a070f362c541018738808b2c3c5848b11101e1cbc006836b160e2c5c0c98045161e0034584880f162e1cbc1b58b07054a14f406886530f821dfc45680fb015615a400c86b4808b2c542a5845b0c962c4426e8045162e116c16b8381083e1ce4110853704b20b1c10180c1048a130200cc3a10f5d0036587808d001a2bb458980190f3e1a9458a4019962e00345878aed0e9202345888b13083e2c244078ab1010a00d41338b150f360b5c2a5831d00de1eec00c821d0d7e13dc40c80cc810b2c3c1528aed01a5003600680bd160d00365888b13011a0c4c0068b090c3e0b2c0258029083e2c5c058851f0702025c04d85770a6e02fc06b8589034e0a5414180850356027c11d8077046d035e1658b171612025c29b80bf07020cfc2bb835f06ba02c40258313036e1af4282854707320e9c06c400d961e) (ReplayFast.packedGroup 6 0x17ac1a981cd11922c5422d835680172c5c012805b162a137416b854b0126019a003c91d088d00060038001162626d4334800f162e000c01285930b0e006c33c88b502c5001e0008b13000e2c540018669121e003c05780270eb62c32003c00f00022c3400687bb102219a458984c50016016c31c80510112000c48789b5004a13941898387005a2b4c2df87a10af2054c21081d10e8e04240d4817d06b60fcc2c3819907f6050a000c05b004a002c2728669001e2c5c18980030002164c5cc800d0f721eec1cf838b0b0e13ac4da80070cd2009458b80010b26000c007838b0b0e0024408874907ee209400687bb0f720e7c00581990f122c1c17a8b9913ee067400a8b0d087a02ac00b4007962a06e40b58169022d0006005805b004a1394334800f162e0c4c0018b0d0716009c00c8669001e1d24408800b035220940128b0d162e009c220800d0f761e24583838b01aa2ac4001800900b60c4c4fb8781033a00542c3837b0822102c00e80db099a15dc15d80010026001a00ec669001e1e245838025162e2c34013805b06260dec208840b0086036c19f825080332c5422d82d7056e1d3425782150b0d005655889f700061e0402f89af0b0a057451c800710f2004e0ed87a0801719a4408800f162e000c0128b090026164c00a8025162e004c5cc85890b06164c58486691022003c02d83130006064c39e84bf03b203d406a84af04062c340cc801d0046161c3fa84eb135e2ac40048293010a20945838b150372008416b854b0c161004037809f03a2179c0d6835d0a6208b41508a5b06da002c52683e4802b2c4c31c89b5121e131401e86b3022627644e6872f001a1e841fb810b028e05141b681670f8e19043df87110349004e5848669001e000c0098b090cd220440078003004a005431c89b5121e044c0c08027056e02ba00acb170cd220440078b0d0efe2c2439e805b004a064c18a8ab104da0c4c00180850716110458a810d0e66116c16b85870bd20aec275814d14b6179a009cb130c7226d4487803d00c22ac400480f507161bdc412868d1406273412981d68023000c583882b0381003e5768b0e800f19240014005961a2c3c003800515da053a002c005017a2c1a002cb0f0e920012006c84f161d0016587800515da19a408c4005800e2c3c002819910562f340068019162600440038019162626c40068b0f000a20ac0cc801f162a20bc301800f15da0244015801509be00ba008c0110ad202ac21e805d105e14dc30180570c2e1c1411680810132004c1c2824b02e601ec03b8aed0d9e2ac404e880b00562c543ca80390ca6137c0b2885303ca0b8c10387ab0f660c22017c00f001a01742b4801f162a116c00c8b13121e001c5878207039a214c1c885370c2e00bc03b817303da194c07c85cf02c100be1c88537049602ec01787a8802b243c4d8882d104a2f342ea894d128a040c55581c3134e18343ca400f801a017421e80ab0ad2007c58a845b00322c4c48780071362066400a8b0f10560c942c980c9070a15d42f780b300da04ec5768091001e00c43d48511030a07342ea8206805f021c1a9847e803f001c3768b0e8033003400f8b1500ba0062015cb0f1612203c5e688a115220a3c3498a03053a1bda00fcb0f0dda001a00cc45d00d1005e2b482ef07a205e4041849e802b1624282804e801b2c3c5768007112e2ae40068015002e2c5400c801f000e2c4c44b8b0f0a2e19a43c18620803f2c4c22d80ab0ad22c3c002882b0332001c2c980c90db61f4c21a83850eda1b2c14380b30172018c3ef821107e20f3a00cc017162a116c5878bcd06e6152c39f85d10406073a00bcb0f0dda001a00acb0f15da003400b801f162a001c58989b101562c3c0028ab9112e20b44128bcd1056066401584df00320054062803f005e004c1c286a10ff20c1440186e90b161fa434988610422194c37080ef0c061c4c32086f30f2a048c157402f800e005c58980330b2600ba019cb0f08ca2f340ea81ce805f2c3c0a880d50b4d00660068017000e2c4c4d88b0f112e006433487008057003400b8b131572001c584802f02de00aa017cb0f1612001c0c48ab9112e0064017833d086a1b14032402b961e186c3498a030ded007e0038b131362066458780ab014e15a455c8897179a0a944fb82090b66217c569853d02c205bc2cd84190bfe092c00c8107067a15f4130825f0a8222fc3834017803e0034587882b179a11941b98b150a96174439f856905920e040cc80ab014e2ae400388970066137c395806b09a2134c17680170056057a019c20315722c3c584880f0c6e1dfc33e82f10c35007e58786ed000d00365878ab9000e225c415882503320b6c4eb887b0c061e1c14d88f311f223d4006801f162a15a4055876d078e13641e183c1087e10c4589854b0e7e0ecc1ea8221059e19ac07f80f7027609542c18083012a06d42e684ad098611c200fc0ed02ba1baa006c007112e2c3c4eb887b053623d447982db0bf21e1c3018ab9105a20945e6882b0332159c232800d162a2bb4019854b003e03dc26c80ab06e6134425f83d505da022c00b862e80672c4c4d8890f008e1904024400d93ee03b4158800c805f001c4d88b0f1612203c44b882d179a006419e87010dd219f433f87ef024a12a4260877304c500ae01b81dd01fd00660cc8b0f0156)) (q (ReplayFast.packedGroup 4 0x2c5c002800300022c4c1058b0e800300043348b0e80032c5c00386910002000c0128593161e08cc0064007962e2c340048001161e000c119800701ba2bb43d04007801e001c58782a50006000406782330a9e19ec40889d710f62bb43a4883103be017c15e81a9033a26bc50688250f0e057441d400980162c52003cb0f1022000455c82a500aa000c119867b0012001c4eb887b004a0b6c471804104fe050445b87a10bb218b42238ae5130a071434c85eb02b600a43d181670d061e9c564813e801f2c3c0008003097a19b2003c0070cd22c3a003c001000600945878233162e001c34885930019001e5868b17004a001c1b98688801b032c006400b804a0dcc34440079612021458a4001961e20440078b17000600943348001000e004c00487490022164c1fb80d5071612bc3fa8587104a002c4d7858513ee067414c815d030e2c8a008cb170cd2204400780130efe00040018025002a19a40078749102200040d488250716035455880030012001c4fb805f033a140414c801700260004334800f0022009458b800d00b60c4c1bd84110816037c06d833f0a4d005e2c389af0b0a17dc0ae8186802b2c54005845b0ebe01d2005cb17004a2c5422d800a802700043198175162e016c012831300062c4c4b589b5121e02243b184cb0662) (ReplayFast.packedGroup 0 0x1616)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088008008000004080002000000000000000008000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088008008000004080002000000000000000008000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088008008000004080002000000000000000008000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 157, 175, 182, 207, 219, 231, 235, 242] 0x4088008008000004080002000000000000000008000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
