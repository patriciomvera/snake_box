import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd216424809) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1388c0)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4581300)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdfdb836e)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504)) (leaf 0x1f63dc798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [123, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x125643274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12589a)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142854)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcbd9031e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13466127c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da394668c5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13683c)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x128820)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14585a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13be704de)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12222408809)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc7d8830e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da394568a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x113e2026a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148689288)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122814)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14d693524)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec798db)) (.fork (leaf 0x19e27c4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xecdd2254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11f637270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x132834)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf025c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d8ca)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14227c4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x146685508)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10d613266)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdc5b124a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14167b4f4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xcdd94242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x13f84e)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762744c)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x14c691520)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xb9d6c236)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12363f272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xd8daa248)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13de744e6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc9d8c240)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc024e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x73066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c848)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdedb624c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x104a07) (leaf 0x144681286)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd1d9c244)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e635270)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12de54278)) (leaf 0x1ea3b4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x145e84506)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x125e44274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x20238440861)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ce12266)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xba1540e815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x130830)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121892)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x134e6227c)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14be9051e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12b826)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x109e0c416)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13d673282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x120810)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13e8cc)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf75e725a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e80c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x129e4c276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12681c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeddd4254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4346)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13b66f4dc)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12fe5827a)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c4f89b)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1448d8)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf55e3258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b8c6)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x141e7c4f6)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xced96242)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c668cb)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe6dc638a)) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 5 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e460881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13a8c4)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13ee76282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xcad8e240)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x133e6027c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c124e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf95eb25a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f2fc)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12be50278)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x144e82502)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x140850)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe9dcc252)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11de34270)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe05b924c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x145e84286)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbd5732e4)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x125643484)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10c611266)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x420740c815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x121812)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1346614c0)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1368bc)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623445883) (leaf 0x14be9028a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeedd63aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x20230440841)) (.fork (leaf 0x13a2544681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x124898)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1418d2)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1322240c809)) (.fork (leaf 0x10d197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12f82e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc8589310)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13165b27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c578a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2043e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148689510)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x12d8aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12964b276)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdd5b3364)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x122894)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14685c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11fe38270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd5da4246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13b66f280)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfbdf03de)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x144858)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf4de2258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13b846)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdc5b1360)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x141e7c284)) (leaf 0x3d83f0780ed1d43906606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xce595242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 5 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba56d236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x105169) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ae0e264)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd95ab248)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e675282)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xca58d240)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe3dc037e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf8dea25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f23c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13c8c8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdf5b724c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda19416825)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11ee36270)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13d84a)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685286)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x126645274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12422)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdbdb035e)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14167b284)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x134e624c2)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c678c7)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762726c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14c69128a)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xd85a9248)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13de74282)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x107151) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x120890)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf7de825a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e88c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12a64d276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12689c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x143856)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd159b244)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb155b2b4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x129822)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee5d5254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10960b264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13be70280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf225c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc758730c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f636c5d89b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11361f26a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x147e88288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5a034)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x128649276)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcf597242)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c678cb)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe75c7250)) (leaf 0x1161bf)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14d69328a)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c460881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbc5712e0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124e42274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x133836)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda1341680d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xffdf825e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcb58f240)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x133e604be)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354668c5)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x149e8c516)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc3d802fe)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c651278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x145683286)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1408d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x138840)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xea5cd252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x14785e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39fe70b89fe9cfb385c4fe4e7b9c2e27ea73cce3713e539de70f899a9ceb387c4cc4e739c3e265a738ce1f132939be71589789c4b38944b44e6d9c4a259a713ce2712b5386e71389589c63252c7188e1b127939ae71889389cd3209c2284e67904a045a732c8210205398e41081009cc320940244e5f904200e272ec1f10c2620da72dc6ef11de1bca72cc8390fde189c3b54e57840a0cda72ac7170dd9394e2b688bb0ad539461ad83651072393e285856a9c9b15bc27e854a9c9738142e785b50be5392626c84db108d34266848dec9c8f03044154e45961a37ec5874e43940a14145034e4180c6017a71fc82d0a9a152c335821707fe00d44144ce38432338c1104e3d905a152c45985489c7725c44b98e39887a20ba70bc9f71bf227e2708ca15142e384e28b85191062045441c4e21940a21f45034e1d946228cc70cc1370a6a20b270aca231c022892711c47b012e20ca71ac9e313c226d443b89b69c5f272c05c89cc9c6f38dc4ee89cb139a38a471b8e2d1c3e2774717898b133626b471b8e1f1c56277471789df138627144da89b71352266471a89889c53267c43a89a09c5f27344e5898110d6260a71bce371c5e387c4ce8e2d131e38a44bf8e2512de388c70a8e191c3a38847098e11198a330c47f4e119c222432709ce131235388671089249c3b38744994e199c32250a70ace1512a5388e71189609c5f387c7168e2b1c4a389c4d889b3133e26844cd898b131a26044c1897b12d2256c7178e1b1c2e24ec49e89371256358c4944e2f929625144a380bb1c5d38de70f8e2d1c56271c4e489b5136e38cc4d6899b131a38d64bc897110ce25ca719c9b7136a267c43889a09c6338c44938df5125138c670b892a9c5f12c44154e1f932237fc4c94e2d9c5638a44be4e2b9c5638b470f8e1b1c2e25344a78947127624f449b892b1ac224a2716ce2712b938ae712896a9c5338a47138e2312bd38a6712896c9c4f25546fe89569c4b258c6fb89649c47385470f89509c2b386470a89409c33387470c89309c3b388470e89229c4338847118cc3198223f2711ce111215388670989189c3f385470d893e9c2b386470a892e9c33387470c89209c3b387470f8cc1197e23ea70fce111211387670989169c37385470b892c9c2b386470a891e9c33386470d8cbf197a23e270dce11120d386670989149c2f385448e8e171c3232ec65c88f49c3338444814e179c26244270ace151c2e32f465d88f69c2f38444824e159226384e412890e9c2320844804e0f801222c40054e0d801222bc0054e0b801222b40054e09801222ac0054e07801222940054e058012224c0054e03800a215c0034e01800a21540034dff800a214c0034dfd800a21440034dfb8002213c0014df9800221340014df78002212c0014df5800221240014df3904e208c4214df1904a20844204def9046209c41f4ded9042209441e4deb8016207c0044de9801620740044de78016206c0044de5902a002a6f1c81300153786401800a9bbf20040054ddd8ffe002a6edc7bd001537663dd800a9baf1ee40054dd58e5e002a6e9c72d00153746395800a9b9f18f40034dcd8c76001a6e5c639000d372631b80069b8f18d40034dc58c66001a6e1c631000d370631780069b7f18b40034dbd8c56001a6ddc5f9000536e62fb80029b6f17d40014db58be2002a6d9c52b000d36c629480069b5f149c0034dad8a4a001a6d5c523000d36a629080069b4f147c0034da58a3a001a6d1c51b000d368627b80029b3f13d40014d9d89e6000a6cdc469000d366623380069b2f11940034d9588c6001a6c9c461000d364622f80069b1f11740034d8d88b6001a6c5c459000d362622b80069b0f10bc0014d85885a000a6c1c42b0005360621380069aff10940034d7d8846001a6bdc421000d35e620f80069aef10740034d758836001a6b9c419000d35c620b80069adf0fac0014d6d87d2000a6b5c3e7000535a61f280029acf0f8c0014d6587c2000a6b1c3df000535861ee80029abf001c1ed80049abb001c1ec80049ab7001c1eb80049ab3001c1ea80049aaf001c1e980049aab001c1e880049aa7000c1e780009aa3000c1e680009a9f000c1e580009a9b000c1e480009a97000c1e380009a9300241e2800a9a8f00241e1800a9a8b0efc0044d43877a00226a0c3ad001134fe1d580089a7b0ea40044d3b86ea002269cc373001134de1b880089a6b0dbc0044d3386da0022698c29d001134be14d80089a5b08040024d2b83fe0012694c1fd0009349e0fd80049a4b07e40024d2383ba0002690c1db0001347e0ec80009a3b075c0004d1b83aa000268cc1d30011345e09380049a2b04940024d1382460012688c1210009343e08f80049a1b04740024d0b82360012684c0f30001341e07880009a0b03bc0004d0381da0002680c081000933fe03f800499fb01f40024cfb80f6001267cc079000933de03b800499eb01d40024cf380e60012678c071000933be02e800099db016c0004ceb80b20002674c0550009339e029800499cb01440024ce3809e0012670c04d0009337e0028023000d33760028021000d336e002801f000d3366002801d000d335e002801b000d33560028019000d334e00080170005334600080150005333e00080130005333600080110005332e000800f00053326000800d0005) (ReplayFast.packedGroup 6 0x38d44df4e779cf238d473b89c313b638dc4fa4e21a00a28f2808ca51149e404451f8e21148140467408a0f1d123a44713d00514753a067408e271c4a276c8088e771389389e4f88e2513aa272c4e689ef13c621e44f04e25a02227044df8e33202739cc4d250119ce639d44d54e739ce640448098e251c4e403c71850139c7625da808cffd130d403e4a28415128d403657f8e051601402e59c8e03167540265a3864f16913f26600871d17fd401e8038fc9106e317c3d38c60a00f20b462f835318c13f2662f8f9b18c13cc67988c891f92321a798cf31106d39be6538e0d195138766578e0f196139de73a89af1cee3ff4716898a9ceb39d470e8e3b1cdd38767fe89889c7725c441789731c763b944145005946240145188e1d106614dc5195005905a28cc09d883aa0072cac3148b2ca00305ec4184fff9bde192c3764ffd93023bc44c14ffb93c2278c27684e71be53fe66f98ff79bfe37c27fac3f70a993fce28585689fe303746f84fef8d123faa7f6cc45061a311a7f5c68f1be53fa641b8dcd1b8a1d4a7f3c46d07e20fb27f2ce131de216a40bd4fe3988a0c046234fe18ace36946c08df29fbf20dc3aa88e30ead3f764158d8f1b3212f27edc5a5105d36962b18da50acd3f66129824d1be13f5e2f1850f0ac53f561a98ce29fa72ad455b85bf105d3f460c188309caf20ec1ad8e569f9f20b409a834902a53f362a3882c9f97386429b88329b57368c6d585649f931f9c4174fc7905612fc6c58fc5899637ca7e0c22119c620dc16c82d11a563f027e1c7d70e621f3a7e0cd111be13efe19e834710893ef631386c09f77128c4144fb9822205ea6f2c2f705f237c26e9cdd31b6a37944234fb7811a023c6f64fb585860b046f64fb3906a1abc47186b09b1720ac25f8d8b09753ec641c8d0d1a2e0bb27d7ce9d04353eb635588349f570e4c15483889f531d4441b4fa78d823c0c35b4fa589d213ac4234fa38efe1dec3bc877d1be6138c27288469f4331143c08c469f3f1b7436f8df29f3b1bd446786f69f370d1441d4f9981fa3c127cbc83b066a22841974eab9d560cba7cac831070e0dfc0bd4f93956a064c55b4f9197421a7c5d14d0b9a1637c27c7c6471bdd3e3632386ee9e3b20cc2e68f1c9e63321c6448f310fba20d27c5c56b116e15a27c4c83906b60cca7c3c6db0daa37ca78ec8330a6211bc2ef8f1c9e7320e430e8f391f0b1e0c3c488469e871c8c7a14f8394d629fa7c0c6c1118a1aea7bfc0c510553df641d82b506b63da27bdc6b310693de631387b11df93dde36088c70d7d3dd631086be9ee711d437a4f719052365c6c9849a9e931c2c7a44f6f834a20ca7b6c76f11ce1dca7a1c5e91e853dae41d832d114e0cc2728c3631ca13da6196883a9ecf31cc7048c749e971c2c7a54f65911a06927b1c82b038e031a781cd8f1e053d8632186f49ebf31146238f5d8f1e1e446f94f5b8c4e1fbc35b4f59818e20aa7abcdf30c161aca7aac71b1db13d4e415886901813bc6778844d10553d465cf8bb29e9f302c7038c0c9e8f324c7a34f4d8c3a37ca7a5c4710c861bd27a4c4791016190c3784f279e4e32727a3cf2719353d163bd8779108d3d0e40488189e83178c2ef85eb1e2620c279fc77110713cf626088b709853cee41685471b56151279bcf3710593ce641c876d11e61dc2795c7ef1e553cde6d88dad0a853b863f78ed91dc236546f94f358ae215d44234f33988a0bec6234f31990e0e646444f2f8f6e0cb2796c67d117619ea795c6270d6d3ca636b88469e4f325c7058c989e4b191c2fe85fa9e4714543b54f1b9e3620aa790c35b10713c461db870b0c863c4278fc59f0b3a37ba78ec8dd0b8d3c6e25d88c909793c6623a849c9e2f190c7794f158e2e1afa789c83302e23bd2788c4711e1f1c843784f0d8ac623542b24f0b905a151446a85429e131fa43f688469e0f18843394f0585aa226416b4f039b9e37ca780cab503122ada77fc11306ba057a77ec67511d619ca77dc6110fae1d4277cc1a710653afe75f88349def20e47668e589deb068c4194ef38e2e1bda778c06f089e20c2777c833039a06b2776c1ad10653bae1578e589dd30a841994ee7840e080c6f64ee580ce10fc41a4eb984163ae2771c5730a993b8635b8dc10d793b7e08982e69dbb189435b4edb835a223c0d34ed98d7e23a435e4ed78fde1ada76ac8070faa1ea440b4ed38b6615fc2f94ed18b9e17544234ecf8cee239c33d4ecd8e7e1d046f74ecb8b2a23646f7873f0f9d3b2634286811be53b1e41983b502ee051c0d14ec5894220a2761c7130e32211a75ec6c71d793b0638186fb108d3afe75286af1d7b1b2c6f94ebb894a20a2751cea11d463ae61048dec9d6f01b40bd4eb58ada234c2b34eb3856a20e415482c5106e1f947574eb1819603346f84eaf8c1e1df43a94ead9062060c43f817e9d570abc39e88369d5301b43f988309d4f384c2d5806d074a05ea752c8350d56371c3574ea390523a841448ded03c20862750c8290512018c0554e9f84b609646f64e9d848609246f84e9b996e331a722ce4516313a667228b169d2f391458a4e959c8a2c4a749ce451621385670a8a2e9d2338545164e8f9c2a28aa746ce1514513a2e70a8a269c2338445104e899c22287a743ce1114393a167088a1a9d07384450c4e179c2e280a740ce171401)) (q (ReplayFast.packedGroup 6 0x2dac801d00916ad39f65948e7c9d0b2c9c7424e87964a3a1a805cb211d1d4026749900920162c7c8018b2ea017402c59e5009a0122d2a722caef1c893a665768e989d2f2bac74b500d95ce3a52749d11b1d264034572902915e940368068b02a2372b3c88ccab9222f2a8c88aca8d222729f4888ca691cf72954741d00514853a2e4f38ffca00b401c8028e8b1d0628244f28e7aa00b401451a5007939e39be4d189b89ce324dc7384e1d926a39c274dce9b1c3a39bc6564e1d9c3a32d274dce9b200e39bc65550079c3a32ca7b3cf6718e2401c6334f679ece31ea807d00f18de401c632500f9ece31e2735ce6b18da401c6314e6b9ece31da70dce1b1f92302270dcf4f182939b67368fc9180d39b67a78c129c7738ec7e48c029c773d3c6074e7d9cfa38ec8018b369c77402c5a24e7da0122d4a742ce851cfa400c59a4e7da0162d0a742d00916a13a1e7438e8520062cca742d00b16813a1e8048b4e9d1f3a3c743900316613a1e8058b3e9d1f40245a64e459c8a3a3c8148afc9d1f40345854e999d323a3c8148afa9d1f40345844e979d2e3a3c8148af89d1f40345834e959d2a3a3c8148af69d1f40345824e8d9d1a3a3c73f8a0d1d0d3a368028a389ffb3ff47468e851cfa282a7fed005146d39c67388ffd1c7639b470d8e6b201d443e283882ea21b0ffc01a8828a2170aec41c82af0e6e20da884cc69204231aa883cbf517e6441c5f9828b17e9441e3838834a20b20a401980ad0156085c4318fd89a1320ec405880d10660cc419b81491a11440e6fc813f021e03d2880cdfb0c96188c2fd50ff906604d47154ff38ade3fca7a1cdf9054e03e407a4ff5905a15cc7fa4fa39bee0214036805e9fcf37d47f34f99906e0be47cc4fa58ef21dec7d28fa29c1f383c7a14f259bf63c9276fc7ef10721fcc3fa8edf10613bae1508eea9c9b393441650fd90620b8c172817aa1f7083472a50f99c5a17b2718ce3110753dfe37788cd0ded349e41b8d271a560b527a9cf531efd3c167828836a1ef37fc04150f585ce20e2879c5ad106143c670285f2a1df153441650ed84da20d2875cdfb0bf543a63a98836a1cf1db441c50e58eea20e2871c76f107143867058804a1bf380c31f50dd8ed620e286dc7731071436670683baa1af02bc41450d5893a20a2869c49b1051434624f8828a19f37fc23550cd8d6220d2865c6ad106939a67788e689ccf384c73350c99bf6077a863c6af106943166fe8428a1870b4441b50c19bf203d285fc26b106942f61378834a17709c441a50b984ea20d285bce07053d42d61398834a167380429650b19bee017a857c0a9105142b60598828a15702ac41450a9815a20a2853c0b1105142966fa8024a1470b6441b50a1859e20da84fc2d5106d42761698836a1370ba441c509985e220e284bc2ef1071425617688389c1338241bb509382aa20b2848c1531059423e6fe8056a11b0cd441d508b865e20ea844c3331075421e198883aa10b05f4418508382fe20c2840c181106141fe19b883aa0fb1d5441b507b8eae20da83cc549105941de2a1882ca0eb152c41650738a8a20b2838c759106d41be7078818a0db1d3c41b506b817e20aa834c0bd1055419e0d48832a0cb06ac4194edb9db620ca831c4c110554186262882aa0bf12ec415505d898620aa82cc4bd1055416e25f882aa027383c1e04e2985fa0c0c422503d8a1e20c273fce7f207a27ac4f689e313c238d4714903d13d638d44f089e313da134441589cd13a226ec809899f1c462682714c82901a620ac4e589d11376404c712c99f090a268281ed03d1c4a27344e58e291c4a272c82d903d20b2404c4de89a31ce23ff471d8e6d1c36403c735893510ba24da82dce25139640f441489b7137641648094e29936a26ec7149012a0b3267c04589a09f0f2f2c7c38bcca0af054441650558e0a11e472d5053841e08446f650518c4e3b5a827c6ed11da1bca826ca650aee299a77dcefb106d412e39086430cf541261568dec9dff383c1d983c099c333a46708efea08f030c41550459bea191420883ec9c9f15bc72750439d6a3694820c5731be5403e80789489c4b38944ea4f319e62323281fcf31191540f671289d69c7738ec4ba4ffd9ffa261281dc03119d2086a81ccb7d04962dfa81bcab50b622ada81ac83b068640841508334a0672f2c3668bcca06301b438d882a9f1b1c2c7c686ef0c9237ba817c2191a4e086a816c57b02ce37cc815ce031be140a65798e2d15e1409e5618ac5156a2adc5548891154140965be868716fd408e3838701040a0862810c7b306be20e280fc22110b6087280ec831030240041778cf51bc9406e41d82b920330d7471850178cf63b3c31482eca02b1f543e988469c630cd444f832c9cf31b2436288469c5f20dc0f482f705a938ce21d843f105202cc42d80ae9c3f20dc0f6839305a138b62f088330396073c41885e7105538ae41981b51edd38de41981b5034a39d60bc81771bd939de28a85629c2f09fc36688349c2320dc154834105a1385617588389c4337d41f65011a022388470a8e111d02284c70b8e771cea38dc7158e2d1c3e27cc4f089f5133e38cc71789a1133e278c4f0897112e6026424588289c5f25e44c68e2f1342267c4f189e11302260c05b84a7105538be4cd8989133226bc4e18e2f13b139d673a89a91cf2) (ReplayFast.packedGroup 6 0x3be2933c83b026a49961a1908aa4c7073441552618ade1424729525fa04219da92ec3a10711496e0368ed2a42701a4909525986762112905c833038a482a92bcd8d1b2e416292ac56f1be5363e35b92050d82363c6f952538ae2159a7fecef1200138d63f9844b0d6d36262ff90ea9b2336446c490589d033a0471a8ffca4a30b2c84b521d836a4874417524f96ba2dc2926ca650afa299a925cc450f3e311a924ca6502c2299a923d1f92145491675e8f811db2187c2208df2a487111c6f752419072385444d9096a47f1b2c22086bca47b30a461d523b94ca15ec533523995162a4a7cfcbcb1f3e2f326c9cd9b1b26431a6cacf7b1b2a3eb291bc60321d539e633787af1cf21b0291ac16d02de37b287bc06b21ed48ce33b88e50cf148c641981b502563be2917cba3175548b6532857914cd48ae3f783a5107147e617a91f8a4531b046c786b6a44f2ad42dc8ab6a44b06e40d98844a447104c41552219fba431a90fc56f0ada15947e58f2ea43b140c416521b93c6278407080e71be148667e5882ca42f2f0c5ec52159b0235d42b6521380c242c2908cbd917d5483e58d91c91639483641981cd2417050c77a520986b641fa903c1f72191481630d86c11b9619f28ffd1ff1d7a1af2901c1c71e2548067648df30c3619f28ffc8c70886479a8fed0731af241d270bce171be147ee2819076a3f30bcc42251f78c363cb28fac1c7105547ce29785331bdd47c65498aa8a31f463c41d51ef90760d748ea51ed9b9e1afa8f5c4131ef147a621c86b4a3cb20ac39291e4a3cf3af46f9861b0d814796415844b0826417a8f1c8331dea220483351e1a0c2231482d4f57906a3afc75e84391ead477e1fc84cb1f75477641d813523b720ec1a18f96a0c720ac264844120c5474e8e9883aa3b320a438783fd23af20a421d85d321a9475641d81431ed1474e0a183631ed1474641981b30382419a8d0c835087246828e7c6950d22211a8cec837232646728e6c837069220b428187a720f5472e8109086a39339740f78834a38f1bfc3868f449fd73fac2dc85bd238d3fae2da85bd0b7e16e47f58846a38f1a4c6f951c5a0420d8c33951c399fe33ec85351c18c1244028dfc349006608628dec829005a039c85451bba042421a849c82d212221ec84951b9a0420d6c33951b781d603a442251b58f6239da8d9c539211546c60988deca35f180430a90eaa35b1ebc2ba85669edb3db441c4fe18ce619dc6df8fe0a35714f429f8fa8a3530fd471051a7854e0a946f651a58436225c10f51a3906a10cc3f291a09fab338c7ea87a71059468641a861122e1467e6f98ec90c3a19f28cec83720e241ec30685011be5466e83d8dc91f51466639987351bdd465e30290eaa32b180c88051918e664642881c16d2205464e3be877f1be538e671c8828a323181c880518fa116221483f5049855641228c6c1e12191462e0f290c8a313043c8605187857e0af46f6518583da0d3c10c5183856646061c98388a2ff19843338fa89d571cc47558341106d45f60148145214945ee39c873b1bdd45e62c4882ea2ef1ce431090eaa2eb1c1c1458834a2e71c1c380870510520d24019821aa2e320d43808fac9dab0d0441d82a11cad38363848e0d0baa3b52856c829215a2194854516f86820814844516d80ca435a8b5cc27187138ee60d8bf71c7545a65e88be2a2cf2e9c5e05165974e2eea8b1cb83172d444e8048b6ca2372d645b6500b96b22dca806d00d20153a5655d8ad09d272aec56b4e8fa2222a9288cca8f1549447e5478aaa9cf739ec53f5005a00a2972890ca4514b9448e8028a56a24b291452b511da23a44945f2511da23a448c5e9511da23a44845de511da23a447c5d4511da05244745cc5029a00640a45c25003a012400c5b75009a01244647478e93164540268048b5aa233446474a911b15d1446688b911915a5445e88a9117157944568889115154d444688891131521444673d9111150139ee7418e7b14d93a0e8028e8314b139066fb8ccf1d3e3902802ce8b200a291a8b0cccb199237d40218ee700493b4e6fb808d00c605bc02f4e058b9e38147694ff984a61a3434b824d1ff140b62bc81652059457e3948454a2bb20443d6515b90221a6a8acc299009544a614c803a9e630dac12b4e6f874e0c6a803c3b906d139ce1dc81189d033a047394ffd9d0227447fe900713d13a2e7408e8b1cde274a7e4cfc91e613d9e7b39128a2af3f2489451559882314a8a9cc4318a145466208c50a29f3084619514d984230c28a5cbef1c3545265e38bdea28f2f245ee5145978e2f728a1cb9f176945065bc8b8ea27f2dec5c7513d96f62e4289dce7d16c9391656e8e44a2732b7c722513795662b1a89acab1158d44ce5598ac8a2632a1c54d5011a02229e2897d01114ed39ce4e88e8a9d033a0473989a69d03268c4de4e9b99423a6a73fcc9f1d353a266508ca49d23327c652512da25a2982713d12d14bd4046896901114c53a367468a48a25b44b47138e911d1239fc7408a10a25b3a34526512b9d1a292a74dcca31d353c9e64a8f269e633214798512999063cc281fcc81207d449e63f903e9ecf31747b34fc998b63d9a807cc59201d39ae62b8e6a9c372ff470d4e6d97f639b27a7cbf91e9e3f246024f4f9e9e3042892cbcf22472ee4890cba5223f2e5488ecb812053))) (q (q (ReplayFast.packedGroup 6 0x71c823539f825e04cc6f652eda5da20a29cec8d71fb54e6e8fc80df01ca3792694cd291be149de5e5927717994e665548abea59720b41fe92caa62320a44db9310a72f1c8441553959caa232c77953938dee232c37652858fb64a129c8d28510694e3e7c98f01108943de75890f6a6c74adc9b14d25a1ea349484b527b84b20784101927aa71b20dc3ec92d6a7170524664820b00524df29c4c029043138a606780d11c523ac29c3c481209d496619f9258a05f027c050902f1d61409e5629027153e2aa29c2c82f0fb610e47ed5383a0ca21bc77a504f8e36413a79ecf3d10554dd641485d326e93f0e3f78fc2a7030254852537f83c2088a9becded1f6e42929bdc41126f314cc1f88e20a6ef0c1c42250458a6641129bac8290e160ff48684fe78a663f9a9b9cab525e62ada9b8c82d036a42427ffcfff0dd94dbe10e889504354db61a08faea21f443c282882ca67f0bec18a88391be21e3c99f536b850e21129b4d02f207637c29b3d1750de54d969858c2ca6c70cf47df9315050e4d8614890b6a177225485d535f886e37ca9aec36322dd4d6e41c835d21e94d6641c835d212d4d5e184878110714d5624484871bdd4d4e6e58f2ca0d741a4436906aa6a33bc435b534f8e2e1ada9a6d02106b620e43f790e4a69703e407d90e89c0f381c4235071a0e220da871c83921ca234c8715349807e3d4a9a3c8370fae1cc48384e398b9610ec86a4ee59dca38e29a1c82d06924d0a9a2d2991bfa37c2838d0e911a241c29a1c03320ad4d060178faf840a3eba99fcdfd1be54cf641b81ed1f814cee31290eaa673395438b8fff8c9a3ffa7bcc7171ef1465e39c9196a66f20c4840886921094cd614491bea32f191c8cb5333905200bc14490a6a6630a2498f532f8b2220ca69cc64d1e3d34be6978d3910894cb63d88e589f7b1c5c7de5293906e37bc8bd9292a65737bc76686250c8e43aa994c591105d4c9e08481312181443e07f910f106d4c96045848510554c8e5b48b87171240945aa911aa5574aac0b9883099f342ac67c90a8a4a71774929532194ca299c0b281671be13f162648fc4a63f07b41a08218a63b415c6879090a63720ac82d88c320b94c660f38220a62f104c82d5315819e03444225313905a0d0441b85030f4e41ca988ce811d164a544e54e3b842e227c10f514b9c0237ca72ec8350fb639727e4c7af0d0648ca941c8352506432a884d1091f91441e883914a9c3b38748838e3a9cd744247354f4fa20e3d3a895ce7122554036907900ca01339c490792a720122dca743d20f1d0d445e73892a7222e2b5a742d20f1d0944ee907913a9c4f39c47134e8d9ce23a32802d2a71ce24012896ce712259400e738920f254e400a889d2a71ce2483c8894e8f9ce24a9c74751159ce24a9c88a5029a54e39c49079029172d448e9538e7122454c3e9538e71222e2b4273dce71254e39ea741ce71254e3a0a745ce71254e3a2a740ce71254e3a02888ce71254e44445555131a25e44c28abd10922ad3d9e8848f66a01f4424807514f9c3a453a8a6ce1d229939b68838e6c9c37441c5f88e1aa61b387460e530b9c3a307a984c11121814c1e23e86eca60b04f40a08deca60720e40899080a6030a8441c52ff9f9620b409a883aa5fb20d46f786031f594bee0a381491bd94be6844888720fd4bde8138a8915254bd64158d59080e3f1a973c82d1fea0fdc2b992e6a5e716f42dc8df2a5e320b40da813520ad4bbe3d98f68a5db429c42c90d6a46f188c91b52eba196237c86352e9905a43bc973c8d11f994b965be8ff916fd4a163829284a5c7104c3d88672a5c30924017821e9dcb3b9441752df905e10e42dd8fdaa5bb20cc0978e2aa5b7278c26889e0a5b3037c06e8fbea5af1cc48c9907aa5ab45ec9528deea5a720cc0a181c520c94b466268c4f1f4230dc61d52cf8c1e37ca966c82d07e24b2e2e99072a593311494c8c46a58f20cc0e3808920cd4b166228c470f2a1e6c76152c3a54e39c4741904d1f054b061a48135257f422c4549086a57b45d437a52bb906606d409a8eeca573086c95bc245048e211295ac40107de3882959c83b069204b484452b18b1216444188173255f071477650f391ae43ca956c6410c8a37ba955c58b105d40463c0830b10714a9641b87d72553181c7d4512f9ce244bc9548a531c864a9480852a99c4e4042721d249147d387641d8c1722163062738ca051ce228145038e1d1c8620ba70ec0ff105939c641b910f140d4426884883aa54f4a9c738910d1c394a9e4168e1d006e39c2952ce8d225948c64198089039a48c2951c13506b60ce2950c47f081a46a294fd04d14814a761ad90f4a53700f401390a4a5331e7c3ce8df2a52f11fc2068e20a52b278c06989e0a4df49bc86d52938c0a3ea26c1cd831ac637ba948c82b251f11f423f8deea51b371c6de86c09b97372c6df86c0a517358c6b0905ea3db370c8f651df9052132c1fc91df251322f48685287899a133c42351dfa3be20a272ec8351cba4a1621d8faca50722fc7bd5281905a1e942818f0aa4ff3e6c41b527d906617642e98ef9025620b293dc1f5219149e61458711106949de69682851be149d66bf8d7b21a53c6e415844b1e3549ce2b7850b0ac949c66d38564a4df370c86e526d87160e22935c4d509a6211a910cd91244149a641981b5026a) (ReplayFast.packedGroup 6 0x4d5494788331ede20aca03921d24063c2c4188d8327a1361e6c3921e9a371c5c41d838104b2346c6908d231bf641fc81091ff10760e046918d2120fe4084a21908b236650246fd8d1b04b2514438b837b070e20d4904835906aa1f143e58f1f21fe514c208864d1ac611fc9198ef3240a20ac8ba870124c2407ca03824f105e491c28192e90ade4954a2593851b1a1af28ffc83920a236148ff862720421c5c208864d1cb208c433951ffa8aa37ba90fc837243e1654417521fa8121c5c9aa928f1bde20cc41584110a66358c9ff9067258e38b4418856d243e1fcc2b991fea8af47cc2b454558a223bdaa29d439105d3c7ea278f1ea4c3419c9638e2d10621fcc93091ff1faf102c2b98566a48f428c41b82f5281220cc9129067248e070c0e0882b1062104c7eb928ea8a320ec1c0882d0692422c09a88331e3e513e4058d4d1a96122499c4d399a72122478f535fa6be20d2a26c5710aea3b0a9a2d35726894b3e1a5834106924b3c4165449905a15cca24544b905a1b2c3638ebd24aa51261f792e89a1b20c40e390831a1a4002a23c09f01420862a22c8371c220d04688cd11214551068d98f96a48b3fcc7168e771d6a20c42b981c7248a20aa9afd35f1d7d396641a901f0e0219243e586f6a50720d43639282a3ab20ec1a481351f2d4a7694e8838a87b20ac418806b038e3d8c67f9082a8870e046908d231bf6510c1c08d231a42463c41d837f070e347c6fd943d068220dc38b935b0e62414469c883323de07148ea8fe520423962a21c831288620c41c094410702463c41d8731068220daa20d4410b3220caa21c83923de166441954418fe620ec8f791d520421c5c31390511cb2439422485130a1a3e9c6f7864d080a471269cc80b1a7239529adc83902264d6a9c3c80b270d50fe38b8f60a87b20eca04920b09123c7aa1dc06b278950e62ca85971bdd50de27e85af0ade42ca9b5c28f26d550d68fa91e2a86711fc88e512d95c6501c570514fa29e44b4a188a5aa25b44b4539543194ca299c4458a52a67f311499f8c46a85f20dc2818611285b41b47d4c8f11f5146ce97f91b3106550ae26b84dd1be5503ea078f689b43361c6d08deea8530d040f18218a84f1ebc3498674a4130ad49045425906e43a4470907aa847164c4175187999e332c41c91870742044470a54218b1220baa0fc595105d50765209121105a29bc538924914a6449277cce2d038e488c2b34f6590663d9477c541b906a1c1c863506f8bca1c7c3fb906ea407480c41954198b1220c2a0bd4090dd93ca63678f28a82b20b42b784ff20e94a0e3079282a82736648694e7da3920882967c8370fae464c96b934709fe4b3a78dc82b0e4a3c6a88ec71b0dd944ce4198f6f10e6419289bd13722662ad455b8aad1542224454f4e71906e1f647d452a782e24b1a743c8db0f9d4c2e98583b710754c2e4058f6ea55f20cc0a192aea57320ac4e58e251d013efe7df92b8a03b407441c5107a20e4c2a70dce1b2615453670d914c9d2f3a5c7434e279c4e29ca8a7d12d14e94c2e985914ea41f4c2c6174f4f9e9e2f445f44e1d9c3a483c9538e7122393a16742920f1cfa2d9aa08ce8516c54c367428b609e9f3d3c9864e6d97da39b2a07d0211075503699284731055502e3fe83a51061502699284851055501ea03882f0bb206fc4145407905a175c4175405a64a120c41554039b6e45da948d3551066024477c81cd25214f566ab93d4a1ef337487b52d7a5ae20da96ad2d5106d4d769ae883a9e4b1cfc30f8f24a6270d24989532781ee4c9a981c7f310621fbc9159302a54314cc9505401836a06ec90e9074a5eb355c97a530190761edc3d8930120fd48de3209236a5834b0441d53ff836a06ec90e9072a4fb172c93e51c18e6647028e6c341239945be8b7883aa2fb082c8be4eaf9d5e20da720ccc91c8149ee15e927a9fcf10347f3514b8d1a3f6434b914aa08b0fd48225377988a311c7f19376a67f0c5c99f5383a70620ca975d2eb10694be697c883a9dab3b5441d4e19a55638642e18ef4a24344ac89053fd8e0a11c4379516da2da20a29fdc3b71075411e415806b208d4fe630386b4a7a74f4c41853f79c5a071c879d0f310614fd670985151fa24fce0e38830a7e31fbc3e753ef856e0ae46f653eda4aa4ba29f5c09321614fa63f987ef1d5a20e29f3cfb521914f9641d8eb927c70d0484553e197d639b29ead3d5106d4f7e02290a4a7bb0d4486c518ba31637b29edd10d07e2429a9ecc7f30d794f5e1fe910d04314f568c9850121d14f4e0e38eaca48f20dc86c9246a4bb05c492e518385620acc6f65181a302460c1588deca73b4e7441753d1905e175c281939c9c47024c04a8deca64b4c947118828a79f441c8a653cd96aa2d729e5cfa110714f269d693b110894f1e7418e7b1f06492452953b7a76e40cc41a53c59056411c4308f58a7872f549e0d30d17ce3d3a9dfc795188d4ef64148ec511663eea92ac57324a94eee1ae88389a5f0a0469753b99b6237ca9dbcbcb050a2f329daccdd19b6278c4f0921b01aa20a496d882aa5a34b448075211a42239b29d9cf331ebe20e29d8cb7d04a22dfa9d7c60721d54eb65bf824f16f94eae5be88a316fd45a68b48e1c9f1f19247c753a98e42104c33b53a790561c8482f53a58e421c1437c53a381a6139c41453a19056)) (q (ReplayFast.packedGroup 6 0x52c471293c69c3b2e4c71294b11c394b0ea588e252585458e5c99162a25b52c4712912d2011445e71294b1222d450e5c991429ea32e4c7a850059c4a4012889ce252962444a747ce2529623a3a88ace2529624452891ce2522454c3e71294b1261d39ee71294b11cf53a0e7128e829d0338947404f83a9623e0a888d4b11c4a4442898d4b1226144bea58912f150e2a72a5ad4b51e4d3d1ea5a8f46a9b32e4c5cd54d7a9622a12a6ad4b11505534e5c98b9ca9a349d433a54cf8e4a103c3394dc5a4ea3af46f98dc52199533631390e49ea708bc7a94db39072142c6d990daa05320e4285877f21b5509e2059426a13f00ac8b04dad81f243026d3c8391b4e3f6c6d68da321b53cfe41c850b1b4e3cfc6d68fda9b4f369c6d98f3e9a7f430c69f909ea00752c45c98e252006458ca5b9028a5334d5c6ff9298a99700cc85754c9a392407a84dd3572135531e2098d8b1fc13a4e7498e96a98720b401994c2a98b227410b54c3905a03e4a60c34f20ad52fe4158721262d52f66968d171be152ee22294aca9730d3c10b54b7a7562da2a5ad4b51072323c3fd8c90a96b323ca058c90a04f2abc81354b38b620644418518981f24622863c8350e0a431aa58d42314f552be4188aa1155a4bdaa20d10b28814c7e6728df0a8bf30ec5ea945ea0d700c4124936ea4df15442aa926ea7434d9461e54ad8c9619346f7549b9aba35648c9878f106e0d04a4d5499a93e08629c4c2892711528e14494a29c2320dc0f68e10a36304e48d85477a8ee20baa39d11b29533a54806536d9be200bc9b654779b82520c41c8d5d1ab2357ca3b94390c3243ac871883b23261e3c41b8341295220e4a3b94390c32520c6ac90e321d6357c3748fa6a9531f3c15494a71ef61b847d354a7906e07b4a53549fa21a00dc41654778b2220cca4e8dc128ee508c41c8d591abe527ca54880d107651cca4c94ad291a187c41590e30d763e9c0e392c701123bc439386eb0dd206d470c93a120d620b404f80a1082a46a498f5499907220dc3be861d21c551cea54880d100e16446e094772846520c414947329314c7e102931ea95b52746e0948310723dec37186e50f621874208867ea9571bd46b390d4a6f320cc0e38e2323c551ce23b949d107620e4a4f88331b8235746ac8d5f291a187c41590e30d763e9c0e3878923261e3c3c18ef10e4e1ba476188370ba251cc15582ad1c46478c8349379105951ce41d8837068208148ea94411e0a20b488783f128e54de620a9378a8e7513487754a990725274a4f85890b223704a3b9423290635747018d591abe1f3c41d948d0c3e438c35d8fa723261e3c7788727106e0aa41a094a9106e0d04154882b040a20cc1da92c7011206cc0dc93a101a23ac404f80a11a1a0e7c1cd83791f7e428c0f69472a95320a4a4c9467294f0e4c85154a583da0882a51c02f04454dee23b864d26f5528682492fb2115527e3d8861d0c9a104433c549d9b7e3734871549b872607b415490a2a93320d421d90caa92f2ad40c68ab6a92b06445448ab715264e62a49c1c7026a06d404483b5035d37066e08dcf21c552460e380892575523ea1188dd10660edc969548d9072187c8718dcf1f01522e712882b139a4a5474154898696421aa43d0eb1bdd4c96712882b13964b6c7414e8b9c4a3a2c9884e25933e268471293251055521654a8aa928ad520e6de8dc921c5508e95594231065520620987250cfd51fe390867ea8fb4c345ba547ba62a3d4aa3cc58d0b1e37ba745ce8b1d024b6c4e65477907220c428a87b124dd51d641d82a9076a4772a39c8350e023dea950c649254151c641d834105524be2a37c13528db0d24843546ba80e17048995469886a3f6a86dcf3f11d2436aa33d1c903da4a128ffc829019a47faa32cb7d1fb22dfaa31ce97157e2b52a30cb7d22962dfaa2fd3c11851516e382945aa50b4a1441a545d81f2430a67ed0ed19fa42e2a2dc43b0d6951662bc85649e8704447a14e97a25a3a5a70ed12d1c394036896900c9d3344b474c5139a25a44e2722d12d1c89400e8969002a22744b48895029a25a40a272cc83707260a8c851544b91b21f3a9d2c4712749469e41b8ded01f220dc8d38de51e09491e1a0883aa4bf0d6c92f52619066071477a52058e423f82a29c39121b13c7e41983b525a547fe414802d2159487e41d82a1068642227a5c7211e954f461b18f6a9b0720b401992f0a4732b0c813903724714d5e9ab90111be1442e885883aa6ab4bcc4174fdf86960d047ef4d9f90760d2409a908aa5a720cc969886f24154916532858114cd489e913882e9f2b2df434b8b7ea8af2b045449118a0db0d2c1a0906ca68b40449a253b9a3fa4ee483a51e5a3ca178c415503d9c5a3be481e8e52a59f193420886729a7320e486e88f121cd3e7638086431f39361e38d94509a3731146238791267d51469478def0c921bd2a21d0ef116a41d2887d10f105d348e6fd8d23105e20a4a2184772871348e691882f2887165c3e585952671347e2cb882e9a431c04a1f51e7a47e479a691cdfb1a46348468f82592886514441d8387070220d468d834b0682361c38b87ef0f62189c8288d390d823bc46c288330d961b1c92a92cf0816515c3f78e130a2214547ca8def0a6649126c3cd87070e0d241a088370fae0d2c1bf83811c2643d418e8d9f2812) (ReplayFast.packedGroup 6 0x181c8c886b510721c5c75e8621081646e2a66c8390fde5332748ce911cfd564641c85152b21568ead1882f0c9a192ca3c55a3906620ecad188a9064a0aa416182c1221620bc3f2864f105a4084ac98d35105210ecad2817126f2540441588290e0a20e4814871b20c638b483294071d8a12b4abc5063a0c64bd475e954d1be534d6419882d06924084019901f036a3edc6c18e3726e234d4ab5931d1cc642940ad8d44ab4b20ec81095a3115256926a2cd45020a401c1b355a5907220c428a9590ab47564c416864f1b3e20cc2c8882ea4e3164441950e78a16439aa5dc82b29764e9aaabd55724e156864f1942b13c1567e6988844ab3b3a04892559b9716535aacccbb722c9565e03690b0a36f278c8db89e09f2b550ca6c8f95223656569b994a89e3720ac20985e31e353d4e1158f52ab2720ec41783b50b2220ca7cec7171f39564641c87f90c4e34e2847c03f211d515e5e28bd8a19b230486654958d961afaaabcaa11062555ca4a9456a6bf356c6aa935eaa8b5514532545fa8be31229a2cc45268a311a8a1ca6529e6299a742c4070acd433e6f98ebd219d500e6dd9402a7173334665938aa27344e47424e459c8a3a1289dd13922753a26722913aa96b52d47444e91a96a3a42a69d4d32285563ea698bb0a9af534c5d74e279c4e535a8a7d14f29ad3a6656d8e98a9ab29c4a6a4dc59b8a20d29b1c34726c539e63da86711cf15286a50883aa9df2364a7753f38b224fcaa7bc73329ed545ea8b882ca9cf539c4145501a8125402a49c171292551bea37883aa413482441d52a7a54e20ca806d10b076e42329eacd5b27a941be3da906e9df3071477c50f799b643da8b0c08722c151aea11946aa64f0ae49934e61882a3982731d10f1cc539968878e64a97b3404a5e4da19ada368284fc133213d429609990a4aaf755ec806558d861e0c447584e77882239da9a4c82b019a4d22ac5c40720b555b64f189e12ada486aa74d4e9188d4c3e987900caa37546c62255898f0e311aac3c24b2a3d33d68008cf52101521655f8e92a4232f149085577aaee521274bcbb7177d3b667788ed8a5eb20ac6ac92f4a22f445c74b4e399c7220a2ac2d19321c9560e6fd958188ea11dc6f74fc79ad637ba830c82b1f8a41847e355098d0a102c33f4fd3956a2adc7e995089f073e0c88f557fa232549c7c14fb38e0e0a247d9550f9ab6543aabec7e528b555ee544930eaaf320ac38d8f551e7a1b1c7e2551d8e8a5472879c8310ff2112c2f1851521e55076a0e94d4a9b32e24a6c54c3905a06d409794c2aaef55c455f52319d3a088a95cd2b91d1648c44da54959f06380ca4a9320aaeb278c06d89e0aa7f278c4f0953f2435488691086e71b15427641b90a310f6427284fc095213d55ce37d87150ded46260949188aae340dc550555baab640327fbcc45188e3d7c18b83151fed55be3f28836aadb380ca15556b90664e0c76d808f1ce955a655a8feb156d559e55a8ab729fb0634a7e556590721df430e90e49d2b40349c78e94aaaf2a8455f94572aae4dcaab1cab5156e4dcc0c8818d2055558655a8ab70322063474e4ceb99d642aaaafd20f18795576a4f90d4aab73d1c74a54dd96fa2dfc7ca94dcaab3188c9715557a4763e0a943c785250d55562c3882e9aef35dc86a54c1905a06d4a60532390663edc71553aba9b24eac99154c1905a00cca6054f59b9a53d2aa9c0e32735554656c8e98aa9f31149ab8c46aa9b183c35a4e259c4a4492aa5ca6f29a954f6a9e8218aa9304bc7a1531984864c62aa3c1c71dd955168168a66aa872e1ca6c554180664dc2a9fce01285554f61128216aa7739248c95539846208d480f5531957e54c2a9bd1251f0554d63808f7ea14b081c8525533a5c237c2a98cb7115aa3a5c5ae551baa36311a8b1cf8315293d1e7c19118a07f40fc7a35473a8e6458aa97d11b28c2458aa96cb5f16e154ae9e08b5d17aa2dc45df9529970e53645d5552794ca299c9908dff29e5549656a8e96aa473e0c54a8aa8aa4326d4414882b13964b6c747551f8442217c10f551d8e8e3deaa8dc315062e37c2a8ccc452532311aa8bc56f09fe41e28bec041010e45f28b0c02922c1444e889903922c554569e49513a236458aa88c5850b0e37baa87cd551d7a11047aa54b3956a52cc55b53f39066508c2c493f31de935f66be90d2aa1b36a4872526fa4de49526c4c6151b11473e5be91cf16fd542e04e8218a3cf1c948f350439c9e37cc2039042aa1316d44235507905a15bc27e90eea1b720e4285879121b55416281939caa0720b42b983f71f99437e3c790deaa0311e42389203105553ee52994faa9ff1c8437a4d779aee3b12a7dd12329f553f6a598df0a9f73e0c94f94b0a9f320dc6ab8d5b0a024b5aa7bc6070c4643aa941d28326bd53d66e194e4a9e715e42bd8df2a9e3181c8bb522ba4560e843e752f59f8a4bd42039061918a4182938cab5157d3db62868f6c9b5f37fc6f94dab9b563f6c6d79270a9df16542cb92fca9db53b4419526d873649b2a76c1b103824192a75d11322c535ce6b990d2a9d31e1c3c68846a9cf11dc1f990d4a9cb19e445c867ca9c72eb45df54e18af24242a6fc607272153763468df2a9b71c5c37a50a580564294117821ca24f449c7a34f278e0a402623893c78e361bd2988c71b27f938967129310a963)))) (q (q (q (ReplayFast.packedGroup 6 0x491e3279247231d426641c909910fe42526cecd9d1f8d42760f5909c9c2f2f349db8e16a5af13fc96b5617ac164ee277ec61b1dfa19d43468220ac2b20ac7e28df308824172aa9d49f04354e6e9cd955301ba3792b09c1c7246a3bd2b08c34926dd583e39086eca0bf417c06984c6aa8320b41a49540ac1b20b42e6853125cd582e41b85030fb2466ab04c83b20360adc6f6560790760d04154918ea7cf4f9c6f64fa380c63e8a82ac80b20a9581638b87ef0c4e48a27eac7a51fa9580e28187d920f552961a094a4ac03203c41955ff8c9e53fa93fc7a724fd4bf641d834b2115476641788350fb620a48ec843b283e11dc23a92fcabfb552c826941cabf704d429c8832a36746cc84555f985820b0c1c29322aa6f294c4168a3f209a54daafbc35506b24c52afacbcd1796173c2ea95f38da21b644234d879a9e352c6a68d86a677181499d55f1a04251c2af7d2a12bdb16546f751df90521c2c8ef55eb8f625202997c3b5265e20baaf4c731106d579e8198ba2abcb20e43d88d38abc752b46c455e1905200bc06690a89e571c5c7955351a6a23d62783c7171e0d342e5eb93c0a88b20dc0f6944499d333a468555df882a19ca680c5031ce1440676691011bdd33ee67d8d00a5db019497652b386c6081495955dd906e0d0ca2ed45d106d3f0667e8fc0a1ef43dc0c3818f1089576e7168cf6abb30d7495950bd9a3e45ea6a4c26104d242ba85dc83b076a367a9efc829051233e2982d30527bd340641a8d012176352291cca93295e2abc91c54cb905206d4a654cf79c261454800559190721ec4ac84cf199e233dc85e5505905e174ca824f5d905210ec3828ec49a93340467d90bc9a8f20e46a38d491a2a37c418c8dff1eb946a66f7928f235142b64149225215955de0f68276a2233a2c8958a5b2a962a548889577105d575e41591932a76102482d5571a22a55c2aeacaa1261d53a6a748c44aba71c9422086c2aba320ac4e6929522454c7e41d82a106ba4232990d321209a20b2849d093263a4c7a715d4230b2238aa930d42324c245e441855b38c4e1c943394d659aca20ea8f1c833038e48d48f15015a02a56ca951c3492545573e1fd92e8a85f50bc41b55cd8e023e3c7bf4d119a22430a981c7cf28464c0a9decfc527793aa67549000ab973d448a251ed93c6568425484a723d955ae399956aab93363435d55c793c6137c4f055c58ae641e2a17c7e5285d570e0f98df09df71e942818efaa85f20dc3d2942eab83416c6c5953aa74b52b49d253599072044c9ac4eb783a23adaadfc12d243d56f6122821a9f533ea483655bb830a4adaadcc721295a1bb2adbcef11c8156d6a568e54ab67438442350cd9eae3af486655b198aa403a9dfd3bf18894ad695a8deeab5f111c35b553b8ef21deca9d546d825a51b2ad6c11320014e669cc9524ab574484826954aab5318a435b543b9056032ca1d55a78f4e41faac4d5891889401e154907ea23f2a24549911f105d48de39f9236a08f20ac06590469a8b2afc74c50a5882a3d6273bce8b1ced4086810883aa91720a44db948aaa9b443c97855799716534a831d4a9206e20baad2d02516a939de890954aaa8355044164d6585524f92a79c08924d1555687f817702f25552a60cd551f3d555641d8eb91b3d396617d8e58ab4720c42c4882e9d37193c9605223a4464e9a9cbc089272d52d6a5a8e9aa2e3180c8b855938d7a239435d4f9d905a20bc7ce813524e13e764168f9d2b26568c41b83430552422c3279555232a20a4a608591105d4656382950129b555564178589106138de38294fea98320b40198343055220cc09a8d9f29824dc43278e36a3cb502404491e49f3b20b47ce9593106604d438086430e2e55548ca88292a021bd2aaac8310b1220ba8f5c72523d553de313872525c555c67499571222d34d674c9138a8f3104c6c552f59aae4bd273fcec9233e10247674e6d97aa39b2919d41116e93e8e0ba8fa2a32b20cc09a81b529264e5c7b255a3ab4620ec4169195026a3e744195195ab463e74ad1883b0c8646543809593105a20cc919882d106606d49559132a46720ac39086f528124aac87f51e98d9647a2900cec92402102c9195195a32a3e74ad151959076568cac99195105a20a4380864f105e20cc10582091cea39fca1f5195905a20ec41988292b461c04ac98d9f2582442c41c9195105e51e4a1f5397a8124e5aa7fc47129fd4e5e9cb86f4a23f447cabb55a3ab4616444175159a2b2041a6c1d31d1be155ae303933aab47568c41d882d0692564c41981352ad600cc6c193711a6a38daab5c82f105220b441d95a32b2655ac16088a9058620e4a7b9479284620e4a7b88290e0a10ec3f290212aaa20ac39086f4aad720b44198d9f10521c1441688330412082c73a8e7f29b534d64168833026a0b0445482c306460aa469a4e37906606d40198135069240846cf91d50416082471b8e75264655aca0480891a0638b40ac882b0e42104ca5f93a90dea4af49d38d8b0ce635fc24782171de236fc6f9914b29e603842b290af0a16142467d883910620e848425555907220cc09a8e2326f244cc90691e31062501c71690d5273a555427d8def1aca39daa3cc82d106604d423b950108ea20c42c28dee9cff1c1421d87e5106604d4a0484772a0211d47b78831280e4e7428084fb1bde) (ReplayFast.packedGroup 6 0x380c99053e3a7c620ea6a6c629213138a671482ff060a4c526a5cd4b1a9a35fea5687170ce540b65338a65156a2adca5985bd20594866b1592191ed141ae1a4820520d5416e6c5905b1afe37caaebd4b72a8543c68dd94a8a5232dc4aa1929116fd4f4610293d0a37752cc8dd52ed83ce087a774c3411dd1375e3398dd70cf53e2688587311f11427641c835505e642627cccf99213a337497653f58c963c1ab16c83b026a58b27a2c82b08263f72803c83b0682401a7d4d27f1f5146d641683fd250146ee81b9373106237f4a4b8df09b9b15cc2018568abd7101c2b98eb4a55b1c9431392290d6e3b2422392ad2bd5439e3c890e6ab3f10540218f78999b023c0148ccc9a770d0441d4ff199ce34ac7f88d3a9b5f49346d79320ab1b563498a4d3b9a76567a86cc1b921b1574e6f78621290d35ae7c38dfd1c2d42767cc909caaa71e94680531f86864c7a8bccded209236b26edce2d0bc64202a27cef1089642126b4c7170c9a35a437a8d69289e1934313871722ea376c406883b22f21cc441b834108221ec433982052882554a8bcc64d0c4e1c5c8bc8d6b2ba61934a278ddb101620348bc8d6b107620cc6e691bb1ba245d431387ef1bea08141258533105a0d248ea946f2582547c10d934d293a34740198829105e46d441d880b1066052c40688071012189c3f795912bca3d1441885590a9e48d4795913327ea3e94a038feb21e146d68da8836aba71ec4339516fac6a4b928ddc6270e2e1ec433f4dcd9bb620ec405883322f2052c6b5880d0c9a189c38b8dcd237645bc4168dcd1056376c41d880b22f235ac4068807101235a4a27864d2ba646d4a7b55d38fde1c5c31395d3105620ec419814b106e53dc102908725824d34af285592bad46ee33f8ecf040a46ea8dad175040a092ca529173106945be8bc8d4f1a9647ca6e6d1791076353c6a5834923e620b296bd2d71be545e641d91751ad2513c32686270e2e10443d88e210ce619fca4f82050496554c8d28e3b06960d248e4882d1a0220ba6edcd691a9a352c99c4fefa2b61a62aa9c6730cfe388412595529a03340441b4d698c9a189c38b8d4f1a9a5024244928f1ad220cc4158fef0dce20ec6ed8887076a45e44188f2b038e20bc6e688371e72442c8b787b10ce5376ea11864d289e502423b84891a9a353c9478d691ada3fbc8ba883b105620cc4148d630c4e1c5c90687b1259e19fc102824b1bb620c48da906f1c5a1c0c6f19067106a4ffca19516fa0d245ba79cc8d927e1373639887d927e14a46aa18f950d1a2df2a19d4a5106d376ea278477091235346a7928f1ada20ec41588291ac6189c38b8f2b1bb650ca837cfef0dce20ec83792909fdf1c5c41d8d4d1a9e4a3c41584771052358c6b68d690912513c32686271de62024403880d252220c47958ddb286608143d88672a86735346a7928f1056122441981c708ee20a46b494090c9a37d43d892cf0cfe092c9e290691066407c97c8d1d246a419c050809f0435376e4179313280e508c9635069848241a2948cd4d1a9e4a3c4158489106611dc4148d6d1ad2193431387170fde1ec433f8673040a4a448da85150bb638b42b494f31bb620b4a198ff324aa3fbc6e68f390eee3b54af452919a9a353c244883308ee20a46b18d6d1ad2050c8e29291210e20bca039312a89f513ca0c882ea867110c79486c2a89f20eca27943328a220a4a1187b11066071c044864d0c4e1c5c6a58d4d257620b41fa94cf110e0edc77693390dee501c6b48d6d0cfe196c79d96051d91533ea288829289e50cc41980892846071c95d882d07ea20bc3d8864d0c4e1c5c9c190671f96501c20895070cfe581476454518e1611dca1f5069847e41a2a19d44f0c9a189c38b87ef1a9e352c6a6882b28664a3ca28840f101a574c3d8882b081e20cc31394cf0cfe195c32d8ec9208a20ec31387ef20ba368c8ee82a12a1a3baa822d045105956669e0959917ad5906a119382a0fb20cc91a92d29b4720dc3bf87771b4641f282ed10b0e62477441b55d39056574c2208d9920b958fea0485c51dd9427641b8df11bca4272b1ec83b05723da2b1dc1d1008e057a976c8291d624bb46f84ebba93e3aeaa7dce8b29f54b0e96194b1105958e61ac91f8a817502c3fd8838a837506c8e48218ac6f20d46aa8d5b1d7a432a982cd5d1ab64a54ad0882aa223366c8c95499840a52628fac415082647d48344f2b9de23caa72fd4070b963dba713ce2714ca453c7468a41147e22245334f9b906e3e6c3d5510d905a443472f51a99f1e46a2ab8d571105d43368668834a22f39ec88b5613ac2620ca73dce7b222133366669304a66f20e4418810d266e345c9205623ac465072b01d603106d5766aec883aa6771ccc99d55bf86ba56faa36d46d10754d7e6ae935e9f47096c7d152b3a56620ea70bce17179556aead5941c99b3336466a9320ac6b337c66d9320ac67384c0ae8568ac63197c5aa562f806a42aa905c833246a482ab16c7b1206a20e2b0ec0312c3958ae41d8f69110641fa8cec8370e621f648ce4ce38682338ab14c34125f1589e41d83412941589639893f0ac4744ac41d95ab2bfa28fc52d8a5306c651b2b10c8290b9a35dab0fd439105d4a369468df2ac3b09248d2561b9c023e1aa9bc75f0d6d53eea7d9536ac331fbc3604fc78c9e4bf284ac2ab27c9)) (q (ReplayFast.packedGroup 6 0x4ae409a8d0110595a862c896a0ad37190c9cb562390763d244e58e812256453c10296232d362a647909405159a3914aa88a8924713c867a489cb1d023c847a4883b10564ca45aa81b5026a4e1c7b24f218b2256aaa0ecf4913963a04415941d0b222b34790912b256656aaa0ecf4910564ca45aa93871e92272c740912b229e2b34a0e8f4910564ca45aa92a12cc61c8420985950e7e1ec494792f6acc720e4b318f4910561c84209910b13963a047c6932916aa190c41d880d25724e5cb504f8da6522d543218f8d281239527c6cacd1d0244ac8a795ab036a3e3441d95d921fe4aba7c6d6732d362a647229551151248e2b31c8370e7250e2a0ed41d2d362a647229551151248e2959d10b229e4accb39969b15323914aa88a8924713c8641d820522164ca45aa882d1e4204d41a483b721120d6c41c873f0e824a3c82752f79f763d82b50d5ab2ceb06d4b3a52b9a6522d547dd962d2b5543fe1058209246956ae566912b229e28fcad5969b15323914aa88a8924715a66aa88e449e9302247a48a892d3220eca11859121fe483456692b9147e2a5cb4e8e8d2d414f9682493e4ad332a24044932916aa1644566880d1076508c2c485970b2a20c455081c7257628fc746914f2d322a5c7228aad2aa24bdcad58e8b2cc63e344db56a1ace659c6b388e449e932904746914f1e922b34b50911f1e924ca45aa941d2cc6071c74089cd105a20eca7983b7209d5a8689a8e452aa259345448a96a23f3d245668a411d1a453cb4d8a991c8a55445449238a9632a64a574f49a6522d549c389cd252a4ca45aa8f4914823a348a78e81283a5a6c41689b72962447cb508d34a6534ca44168a411d1a453c89d882f1e3a3a242c18acca2772a84b4e8e8922762b2c417967714823a348a78a89152d59dea578aad283a2b0c740902d1396552c52d8a53025606d404492b09e3b4ca45208e8d229e44bc89b8a89152d4ca6994914f22563a0474589cd136e3c74994914f22563a044e580891d1a28fc0da8e2714a620bc2c894232ced4ca68978a89152e44dc744932915995a8e740912aad432a6454a9026ac9b20c454f90372c993b56065806501694916a598cd9248a3b52b4fc1e9203d5a76897913715122a5ab4dd12f153244dab4cd12f226e2a2454b5135953e20c48979135226e40dc5458a96a0c7189cb0c5115a22a418ab4bc9e309c22782a21d44310595a561508eeb1b5253326b9c511265935c66b88d72a2f34ba46b88eb4abab142c6c7cd751b1d3f5e3d88fd71c9e37ca9a8c591105d391e723872726a1418e83195d4a0574ed4aba902b1ff5496692c908ca36346c48bc56939b1a464ab48c82b0112071ca1d55e98c9e1bd26c1c82d03ce0d246c15227806a00cc83952a9906e1f94954530fa9524c3c91395e8a33b20dc3ec8731233a37cc47093d49aeb35d433952018c864802b47ca6514ce33642bd9518a7574eacaa1568da816564a7b1c82b01123ac47b1511ba81211e477a54d9aa865364a5b911aa7bb0a3c0de93dcad1720ec0a48f7cac5705c4938882ea33f3b2476787b10816467a7b0c7211ec13c8641d910b20ba3c84b1552b9a29e389c746912b14a64ae451f4fbb8ca2197433b51dba092476a71cc82908f238e27a1d2351e8637b2944d2891f755a26a0385c920cd5a1e74883b729695a164f189e1276a4e8ca3051fb86960d041a48837105a174c8fd56839abe4d52b40d10b054243a2b3fd1c9293159f62c4882eacf7071c1ad829307463bfaacbd2352b2d59e617090009f7320c41d08fb89f5b20d47ce91c91f593aa6a0587f31d5159de0958eeeaceb04d47b2567394a64134b325671a47255426d8cdb11b5215a26b7d27f1cad359e6b38d6f20f1515641c945522013c567788f14acdf0d541ac8844acdb1c8498354fba9f64462a44d4891075521e3129486ac37586c70b4d4b8c4e1ec496755f3abe62f2a6b0cd611a954d3e313934ea27f2a84554513da27a44fca5b8b74a62f4c5c415566b8e42188ca568672a24b3a2c892566983c24cd2b33c83b06924222aabd5572a49599652d954aacc73a0474589cd08e226dab30c82900660a249ef9368a1930824864565fa04248629c4c20b271159766f98ec90d2e5292b2dc2a324b959660e081c9108950b6a168836a55320dc39992a8acaf27347a589b6acab4084a375093a15233e484956538e2e188435b55d7a016575ab28c6170c02521aa6dc70529b5593e2b990c4ac9b2ab4561564b8f261e644234f958bba17a442354378a1250daaebd5d71f295926885908aa3a73ed48e94dafa48a36bab23d4612a8546fe0468fb71d7207848df52e38c9e08149715645a2ea1bcaa36c83b06c60814a365643840a51baae0d5c11055562e41591932a76562aa86d1c9043d5016405859f0b3a501499c4da38e1650fa6bacd750cf93d2638b8f48a45f40cc91750459bde3e3c99d4f3b979609ec5e652ed84864bb2a67c2b71c4533ce6798cff1fa147868f0882aa8a3525c6b555f3abe62f32af4d4972ad93b56a4b902b26e5439e41c90e70a1657948515433a04242326f1c0e100ca42ba837c28900664612701c34106c60ce2868c835072a0a0485f5279844249e4868550b8512542a868c21d293e407c86851179d9a3ce2787c6431e1d3a4e9618a8922323a2cad5911f105e3a4c88b94b326e6) (ReplayFast.packedGroup 6 0x5b766aa8d5729b95b6e6ae8d5f29b95b6666a8cd728c95b5eacd95a52d715b5610495a6a1ef019487b51d3907605e48e956d3988a311c9df92c90f3649aa6f1cde310515b468d78df2ad43189cb505635ac6a55b2987c9b7224a20a47a3930ead9f0e6c1c456cd8ff211249a755d7a952575ab65c5b909fa3f6a7c1cf8322215b26a6c8baa9e43296c79050a1872a4282828caa120a15b1e15493e2ad6f5a8cafe8d29249220b451f91212d6d5b1641b87e50c0e41c2694d1631a515b0e2de9344ad83550cac7510d872a428a894d129221945be5ae916ea8e74b94a3956bf99c644845544d2995422aa4a428e98a1db20d4144806321d95866919961899fb2f2c1418bcc99c7518c92291109cd72a847358830a2df2d548b756b996ba5ae29cccaa110622d54a3e939929ae49348888b5ca2df45bc948924d1e8d45be5aa8b712522550c8b78f46a17320d40f690b9294a338c67e8d28a0a3458c82856bda2c63e0ab5dc27f26413e3680594d8ab0b20e49149584ad275a4c7c656b9a26a535a735ca8923e239aaaecc83b27de5762b5bcaa1155220c46a28e99248a52165448f469cd744449229462a03320ec15a9018a4cb20ec1549264a07f40fc62a8e6aa17320d40f68393217143b641a81ed072643b28cecd571ab6357c8ce5405a80a2b32749c9cd1d022a245498aa9105e20ac74994852aea558a70ac83905f20a8c08683a11c295ad6415806b01963d62b56c6412d595ace96194a916aa544c8b79002a7f31f5c9fc55ad90620744ad6513f905e2a242c48a93227d354e55b85a3105d3fbea89949729665192a39d1bb28e537669e08c28a87b180c9955619a072566a828caa92221372639393489f7307b411155cf905a1e94a0a92552b9e37ca75bceb71061332e41d8ccf199604c48ed50d396ba4ca2701c2a91c054e8e41493a3086a434a69dc17925f55a168928f4729522da4a899685200533dea5492452af5353e3d29292abab2d7c8055351828620ca72cce5926a220ca72ccd510f62396441584132cd539663f78e591062071c0b895d50742353c6dc87b10e7e188c7958cf70eee34ec72c95d510620e840e381711a9e3cac6fd8fb91c4636e467b87170c461ec4796873f0eee372432c8d5120a134ee41a8d3b106e1dfc88f5051a9ee1ec43398f2d1aea363c828961924521054700850b1cd21b14a1e8fd90eee114c6ec8fee9cb316244174d3ba39234ec3a58e589a9f353c6a88d5322015ac67d192faabab188c39f864b0f621fbc99687172ba93c8e3f88f229e07142c78156afa2ea1bd29ddd10b0e6238c49dd883aaa8b4b0c7a393b52a893bb64198eed110e419a85fc83500c642fab56c60522ed57ee7e595fb10595aae622879b188d5aa6abc94b729a55a9e745967314815936529964cad4b36bc7a354d7ab36535ca5bd4b716e159de5d086a7174555761a094a526de45d4aae569f84865a7a78ed02125f144ee4148df324aa0fdc93a84ed218934d6a0385c91edd50c671685df1de94a6e0a4929aac530a841ad82052c5150b641b85030fc21e8ca1654d5a21e140c41b83931c21426e3b1909aaa3f07a4a8f4e8b9d16552ca6a943122494446544882f28c6549481b8aa11e8d3e36a058f8d22221ae2b49d6931f1953ce97985b50b7e1a24423511f8e2e363a7c6d40b07424392b31c39b073e4ada9e0d3c11ad62f52959c82b13964b6c8914f21aa96390c74052b99e8e390c961569b856e07d494e4d0f90720d6c84c5541aa82343c9a1521da80e48747ed549588825252a0ec8350fca432ab11d40923c548c60c792b6a9633af435d55fda23252ba870d0e10dae1b4c6f951b58ba646d2722d1251e8d5a7638b86c2ab571c5c37652018e2e48029c3c82f08761f94a8256a18c9e081438b8d7499d71ec4313867ea7332d54acd94d725ca2dc4b1a949716ba458c9cc4ced99da33aa740ce812a965354a18959cac9b5a8c52d94d52ce62904ace4e77905a28fc8268e76ace344848b1904d148144c68989670ad3344bc88c9137295e5a62802d6a32009535e5c694d6ab1f2e34ac754d3971a534a89ecb8b2b1d5046a08913ca26b50445bb530da61a44f2994d30d16ed3a665608e98aa4b2b04a924e279c4e2a5aab8ce271531453e8a78a96a233453c54c512fa29e44ba961d2c3223144869618a949d173a2c890512b9d1644aa740ce8122413d0e1a5902120fd5946b288dee9f533ea441b51efa3de20eab4ad10b2d294e7e9cf8f42ab2f3324acb51dba3b620eab35cd532cd5380e1028e02aba752b4ae94e7b9cf655c26b9c7411ae5590eb21883aa7a34f4441d5553aaa620da996d32d107158fea11963e999b081c6665289a51220a2ad7c71b2b5d56feadf883aad07355cb4150738cd2199c8395171906a4a848b88deea677191c99d51ef8286442c75591ef10713d267a4859110653d267a489cb1d024ca4895914f226a2a2454b964d227255442c88acca6534ca45aa8f49105620ecb5083b7270e50248275671a26e59c29c3c83b2d42221c7a489cb1d024ca45aa9387159a56ac0da912b229e1624958969d14a6391452d95512bfa52c29c3d387105533e667c8ce51b0648c2b50c83b1e92272c74096a11e9220acb11872126522d543218413107650744e58e81011e0234a02969b0cba19843338fbb1d9e408441c93ef1c62))) (q (q (ReplayFast.packedGroup 6 0x5cfe9bd8dee9fcf3f9c6f755e58c4e142c3f795e4ae7b3cec9bb543da87a50e2b9dccdf2a4d5ce65549556ae6f3e8441b522d9d2e4f82b67c38d2d9d46d68da882c9e3320a42188f18a1c342cc8705289a93e4a229e5d3cb184556668b395989d2f3a5c8235601976e45227b6c8390efe3db2b8cd0212051535e4198e2324054a1e7e2878b250d3ff635f8ffd1f014ca699494d6a50f4a1c7e24e358e4a38d2b7fc83b05424d729a8d3fb10164f449a8883aae5f5cbcb7f9718a7f74fecb004fed988a311c7f6951b0626035c916573580da59e2a4ed14f225d3e161a0820503d2090c1104ffb93c627847fd84ef1f093c8e7918deea907092468d84c924f137066e0948329395cae23b972aae673d0c2aa8fccae63110479e572fa27a48be8a495df2e2a48bc90b572d9c8a52a2b95c4751d993c8e3128f22a657198c99550df9e5641a2a4ec8390c3e527486f5729a9525752916c0d9108939165298e44ae4b26d4b928828a56726d49598828aaff337cabf529f9e8e4a7c916572799be5b6ca9357259056272c96d94faadaf2da4aa8947d2dae566ca31968325c939164168a3f209a3912b91d3ab17555c863d885151e194b463a695d2a4e71ec4939563d828e58f2a97cdfd2c2951662859458999b30a4666952f22ae3a449689126ae3f35cca565575aaea4452ac2c7312b095516a5694f0a45b26d44148f47245a4b0caa28d5d1ff55c767a3929f258537669e18dd92abe308c9e59096a2a730ac6664dd998523334a978dd922a5403e7a58b54ae274f8470d93c32abe5c4c8aa8f3322ae308cb43900f1bb331347d08dd8ae372f2c5e6827b050659ba7eac82d1f0e586c7ea9414ae0b483cb8254eb96d253ac80154c7a98e20aaa97d36522aa3e8461b53cb9e664f2a685d3c31a164edca979164ae3345245d197152bbe2eac90b95432db2586ab8bc5150f62104c2f18f0c9f0b13c47c25715976e45245df90472bbd5a9e89596a6ae274f8470d920f2abe455c626900f2d0d3676ab894aeacaf4494b2b959cacf30b7cb3c56a9a4665aa2702d14717563812a51c249294535868939686aab74eb49e491f922195a968dd96a4a6432f2c5e693b704fe1b54990955a9a734e6c99952efa51e4472a28d68328a13ff6a058ffcaab746ecaad50d9871e436297ec24f244943ce6d796649e3f544c8b353cd8f921cec39c928f0dd9390e7218e8aab77062cadd5711ae224f342c8883b1e3e43caa9bc75d2a6d582690395aea79b164441993cd076a20ea76dd64b1d794f362c88833279a20e2a2fd5192c36517a78fc83302e23c7a789c24f042d474e310928eab5711f4ad552b5a51e4ad29e6c83b2033050c80c56a9aaf25aa481293ccae2320ec2c88833076a5c444158089241a05e40e68ec720a645f48e957118b2220ac41d883301120ed49068143039a3b1c0bc97111aca20da6c0cd7b1b015c46b88883b0b2220cc4158089039a3b1c1da920d02f2050c78988311db65b343fc87170c4e45f475c96091cea3ed497e8dfb25de34e428994ad1bde35843398d9d1a7135866b093feae231644419883b02860ed480c8838ae1f15dca00570d96aa45bab85c27904fa2112868c83503da0a248684f5b97962f3413d82832449376661b8839189a313c6228c47249630ec1858dd8a9e753cc34592f2aaef0e4cabb533d906e0e4c99e5705a2ae5c12702d4572bbd49ae6f5926b1c09390e721966499c300bc6708e3aa00b3a047219004a4871c949218f5aa12f455484b5153a2ae454ab84d1271d2159ae614966aae0f2da48a095a5261938d63108e34ae0b52d4626900eaa97485caefd3cf27c245449d09097a2ae31348a9ce91201f403c8934f4f97aa3d3a8b5d16b1895483e9079152999b483c61f5365a6ca454ab35d365187d411e5e28bdaa2932f0c8a4513797862f6a897d12f226d455e63e91569ecf31f47b3512798fa449aa1dd43b208d521ea438deea137502c84d51d3911e474a7d4c3411f5133be6778830a437192c90d531f825a4c7ab65d6cb105d39ae735882e9e473c8c41c55978126565a6a8cd512cd55b4e1d896d2a537084494d569bad3620e295fd2bf107558a6b14883a9ae735cc41c4cc999923332b0cd6192dc944867459120ab5356a484b5047a08e5ad439395dead7f273451f8e81105a26dca4596bea00b4014aa557039ea2451ab80c6212df9591eb238baa9f730d3c7dc547386121e748089472adff5b74aa156fd8e4a19ea677c06d19de3ab2ad4d40b2b524262b04c35d22fa582471856fba392554a90dc7170c4219fa8dbd1b705fe486a868ce9d256e01948684e07a77e5aac7039376adf349fc84456f7adb2544ab59d24d2d655bd63518ba29b03360483b54b796d2273441594b72d0938e641487051c71585eb0b91ccade707b49c44e93add23a4ab78c67511de19e28c4c16d23115b4e19f8397051a43628dbd21b060a46da724d3bf2d563924b694e7f8c8639fab77cb55249d5a96b5294a8aadb3114623924b061655b274ad3ad27623a52b76d5752dd75ba4ab154b7aa265a0ca4b92e4ab7756ec74e513da27a52dcac756e993c613b44f056e7a77e5aac42356e596d248ccb6b5251858e4942b71c65d22095b86a4f936ea7572d7c5b893aaa9d75694a7556df96aa544a66eccdf2a7d5a0e55b96831569337e66f8cdd28c9) (ReplayFast.packedGroup 6 0x5aa42c48aa11e8e2edc89e57538b1220c2bb1d76527f620cc41c882b2ec620b4ba991209fdf2da4abd8fef29d5448641789b52256272c414882b25b6401488c976314824484813912f159a554489c900b2e0e2e8c7a89325105a1c945b4976527f620cc61b883917c23d2c40388091d3620ec62a8b55026a51f478d84132e725d345508b5d2c025cbc799931f206a294c9d486732e4e186c5448bab2ad24a7c74b94a9212e5cecacc572fa0162da441588291e962d5478d9763148220b496d8acd2e722d745b8976527f626d44e590052256446489090272aa251f49928ba32e9a104c62a847117c244bc89c97071ea21c9461b883718465cbab9dd73b20055d8e4158829105e165cbb1941f2ebd5d8e4da89cb105220ac96d9005225644645668a892262402c91c95512e0e20bc5b4976527f630dc41c8ba31ea23154bb18a531e364acc5508e6b2dca5c7441b8c251e662f847a5971516aa45bc5d5571d936a272c414882b25b640148959119159a2a24898900b24725544b838ba31ea25d8c78d8a53256639acb72960115425c74209904d18aa20ec41785d31f0e2da4bb293fb106630dc41c8be11e96201c404937b16aa2d749488bab1d2e5d6c6668c232b320d0415096f70c9e57fc37f97432c5a1ebc51f8fd320055d0e7839438adef20a441592db139626d496091b3147e4b9c88a90032dee558abadce972c0230dcbad8838aec7315441d89b5139620a441592db200a44ac88c8acd151244c480592392aa25c1c5d18f51152620bc7c3872516d25d949fd8833186e20e40e281132eaa050c1ae8413106e308c718858915422aa45f08f4b08e22d54a119763176e5d0ca319683292e5b5c6b5954aad675acca75575bae2a3334a3995989f0f20a478d8830a01720cc41c900b2c5220dab38c83508763934a818ebea017402c418976527f620cc41c8829107658a4102835b258220b4b3881c7105e1f6428185d31f0e507c21d8d1f28465d6c7ed94cf056e57ec97d8ff500da4f4c9aa86c70c1e516a7c3c829107220cc8058831107659c4bb293fb040a4b0441791b516aa20b42e985030fb22a241ad962915422b344038d091fea3e1c4da8a3f1d162a4c554882d1076518ca9293731c8a47bc0a194892c153e1e5ae8f87259210d47ed87c10b66366c6c692c50d793e1e41d82052eca4fec41988392582402c4189671106a20bc414882d0a06174c6848f8717c22b344da912b147e3a2cb4c95fd2aa246d45aa930d17463d44b148c2318aa30dc99496012bbe2edc90b4d09906620ec0e3882d27f60d6cb1e8fcb2432533c0b782b71a113e1e414882d0ba6140c7fa91b52c363e1c12494152a0e49fcb705671aeca4fec419883910760814960882d2c5220a4415880710121c6c23896710e0a20bc21d85d31eba1f1c6bb94ab099a133ca1c96c51db64fe2b38cbe1105220ac96d89b52eca4fec4198839107608149608a3f1d16272c9929671159a402c89595fd2aa25a644169629184631545508c371746413466c900f28223d4441791b516aa2d7489a8dd9159a402c4da912b2eca4fec4198839107608149608a3f1d1657f4aa8882910564b6c4e593252ce2336441791b516aa2d7489a8aa115125d2c41685d30a062e8cb4c94111ea2403c5f0962918460d6c62a8c3723de050ca44960b1e163e341fb95949bb3294cabd8f8cae5f58045db972f1bb23114623924b2a5d402e2c4882e9f1b58045db8ba31f1a402c5d5922f1bb23a5c5df924b19ae35acb89541ba836432a89ecb5d28fa2b34948913d228e20cc90b93752e2651cca71576590524e54326864b287220babb1cc45188e492cba3952f8f3a54babb0c16f255d5486a5693949fcf165c7f356ebadd652a2b27c4072c9d475e1f891d6ae4f2dc4b939290a8e73114623924b28e5401680296a6ae4f550cb939520aebb4a149bd975caebf52b471b575d8c0e50e2badc82d0a064864ad392cd25a94a8e10292a2aeb320cc96091e30416024c9cf51e390664b0410591e29a1320ec68492fb1bda0d2c02193812eaf527c785523ba7de599a66ccaa1155220c48289463105e336491d9562a01f403cb5c56a996d25aa2baac83b06ba050c1508e30aea720a496087052bfd5d4641485d307fa1c2c78c502b939a40ac88a4ef79ad23bdaba7c70b1e2d4a1ea4b9462a0af0d0c1669056999b4f8470d8ccd2796425aac2d58510713c963139508ae9726d4414882b13964b6c9615375a2925d0caef8f69a066485ab76d61b242d35164da8e8b15262aa44148d451d325bb49614e93939a2a844da912515123d1c41888291d2639ea6eccba3176e5cbc6228c472496553c8088dff1bb1533e419963d1dea533c7b4570599be5b6c6d7564f8996092cb27573bae76544a78fd6d91e3d425e9f08e1b2abe425c9fd97049c1b20a438585d307fa3c6470692a11d9a1fbc41493752e963c94312928721c53c8e7668f22aaeb27344158cd92ae940562db9014ae9b566cb5c8cdf2db6549c828574b90521c2c2e983fd1e3257bab9ccaa1136a3a2c41489cb264a4484b9c5749a2422aa2ba1d47d17462d74b5c97429bb353746b595431756485c5df93e11c363762a1ac833281a11c4a1a526388e2498c88d554bac02552aba3cc452a9e0b6c67a5249a49220b2ba2d3c32bce5662ba1cb712e5d5d066e38dbd1f01)) (q (ReplayFast.packedGroup 6 0x36de6db9390ad5320a485d91b325cd52ae9d0958ea50f5b9494396d6abdb5d8c72c95ec9af35d8c72c9438aadf55bc7d653cba7963092721ce432ae13f467909570ac8f485c89b8bcb179a4edc5df86df2c8d4446b5e911099f74f0ca7594e5177d36f690b8e97206636f2a60cba1298153160f6834f298a4612678ccf119f63f426b8cd711af215a2ba9d753106944ee6ab8d71227558ae544949ca9a335c4a68518ba48a52a2773c8350fca40a475f528da4524a328c1d1831dce3a7c8c54d4b8e2e352aad2c47723ad409e5b49027228a56949274ed996d254b46f45081adde5b02addc8311d3a042cadd90809fdb346c7f686cb1db24f12b75c71b2725593e265964f24f1436e86d8dc11be555d688a95752dd53da65d18f6927c1520ebb188292906546a8e3c5b3238d5c1655096c12e0a37a2acbcfef248a5aca9d8d027228a493c9d693b1271e518ab5dcf512b965ae45e58bcd276e5aec828536d956a2adc8dd90619ab253ca956c7ef1ae64ab2b98c82b09925cc2b64d5d52d914ef641484712779451e8199146a82720a42e984fd0a82504c6f954c1a982356c685551f8cca2d52b91cb692e455876b0e95612a3e559aa60cba1106a4f0ca608d0b96d2342aaedd7631052104c99695db20c1393e7f988b71c9d5ade28587769c3b45ecb0b541ba21248f4b438c49207d585e416883720fe4864ad396169e9f2b34abd883316d23fbc7fe8e9727c24e845df91551e9e56649db923d268a56c4624941aa1e3337cb6d90f09e9f2b3441991651e9e48f4ad891092d0e40fc624916b24964d14a6e94b31c39506e884903f2d0d49aeaea96c9177d37a6b6095a529b15396aa195a51ff936f65d19528a49341447359248a9eb53d47f490e91b7a5392896cbb729a539ee73d911516be44b26f3cde71bd249aab27c3f72c9d390e8958e432d4d3c86b2696a31e4156c662795b09ecf31347b3558f989a56c28a4cc2b187544d65af9134a2af31548ab510998aa4422abcd5792291534ea6991489ea33d448a45145aaf24512813d4d32289451ea699146a2c7458c81354d9a9b2563a7fed4d91759550eaa18bacac5f58bc4145113a22653aab99c55b2e653dde7bb8ffcabcb579441c4f239e4620e282bd05710593bde77b8838a5d74baca0d5005a00a5ada7c2cf8526d94a8e1da92a2a86b11e4a1a571986b65c62b1ed63d10754ae695c94faaa9305b4aa44cd199a2565aa10d1392e0d57f6aa891312e0d5d8ebb187cb105220bcafe882d26f650843259438a8434e5441455fdabfa508441888292ec620ec41792712c5620e415a94ab1b3e50d43e590faabfb164441754218b1220baa55d763265e20ea6bec717295a1bb2a39d68f1e8e51cab76d6ed27c1475e8eb8828a5470ad495154df906a1f94a6f52759052174c7fa840b24ea35dc27c921b2b0135e66bc8d7cae2b174c3829670aebb5d7441a57538c0e5072bb1d763105d5d963e887e90f9d5ace5b496b2a0175ab45aa57638b225d8ab82d7052af55d8e417976320162da4bb293fb159a20cc61b8839136a44ac4149753105a28fc2e98e8b17c21c5c62a9715206610ec38294ab28422a84afe96992aa25c1c9068837184a3cccbaa8a53209a449482896a91512519c5d091d92dca5c3470254679052507c41993fb106e20ec150834128ce20c42e9871708761c14a5587db1012201cb0088290ba61c5c21d8705295609a412f82611dea11d478c95e927ad3bd641981c7107620a46f794ad1bf6536cacb940d25f63bd2b00d0c3221e347c7ed94230f8e50e4a5695d30c423cb4350927529e63c549e9520d8f8e165c2ca94390c0e574aa55c82908ee52aab8ac829201631545f089b52ea628fc745882d2ec62da4bb293fb159a20cc61b883922562e8c826858910622a84afe96992aa25c1c7a8971517462b344da912b2ea628fc74585892d32402cafe95512e0e3d445508831105a20a441c976527f65d8c9bd904d18aa20ec38b8809100e2f842e98b69106630dc3ec8503236a2d5490697550542294c89290512dca58045448e452e1a2eac74b8ccd2b32508c3e385970b2a50e4a5695d32ca237ec3108f2d0e9a55a478594a9296e104c80491b9092238c47ed92fb1fd6406ab8ac837184a3cccbaa8a53224a4144b72971517564eac5448e452e1a52a47a59683292e40aa80dc06d27a54836414976527f65d8c8059753236a2d545d18acd136a44ac51f8e8b0b125a64afe95512e0e3d44550882d26f6315441d87171012201c5f08b691846508c3e385970b2a50e4a5696510c423cb4ab48a89227e518cb728b5d241a20a441c976527f65d8c8059753236a2d5456688090b2e1654a56882d26f61f1cb2888070e2e50e43108f2d2ad226d451f8e8b227e518c5ae912b0b1257f4aa88ba32dca2a246fd8c2316d251f4b4c97071ea220cc5508c5510762f8461b80931c464bec80d8e4529523e32906d20d1c8a575c5d5975a9deb20ec4198ef521fe4afaba9d7632eca4fec419883910764b0410497532eb216244185753a01620e44199765136a44acbb193fb151252748a7883b25820824105864f17c20d2409a8c5516d22b3461b8829106e308cba991e3246a50340498e23226653b4a6d8da327de406c98481b7106a2d548468a532d4e053c0a6971b1d1248e45498a4114ca55448928f832e0e) (ReplayFast.packedGroup 6 0x20bc41d92a3105a580c3b3901b29aa20a42e987d91e160fdc9c684351fb6366cae44d2996d2338c92796a49b5f45049868cdf2db636bc69455658e2e5d8c313882f10525594872877f2d2637cc21a87d91fb55806bb18e592c01581ebb1882f1a9635e2793c82f23b2406c417976310521c14793960720aa20b4ad2941f21aa193c38b8f7322021a8483150d59e4e5d8c41d882f2c0e1c5c4149055105a507cad2901b03da0d0486a847522021a8483150d58e2e20a4a0f882f0ba61c1421d90d527ae5abc68f94aca0ab20a4382871720aa367c2c48830ac0f20dc41796072ec61ec4417956b105220ecb6381352bf6406c417882d29aa174c7fa95a50292051c74f91d705525d8c1c987ef08761f6c92e8d1f283e3b347ed8def28ee36cc3128df31b1a52c2ab5c58910615b1e41d91d70552406c1a08829105e10ecb63864f04160824ab58e751c3e4654a6d910f1062502472f87db2739475e41d91d7040a406c79391d7105e20a441b883b29a204d4afd882d270e20c421d85d30fca53547ed8149028e3a7c3828f5d06423ed47598cd104ce098c9eb8f7127d93d7641b8829105a20bc2e98ff52b4a5d8c41d8f5d08ea46646cb834b2552587a6cbc829105e569441d907f2e323af4abe86072c3d3d76414882f087620dc41685d30fca3f6c7fa95a51eba365c94451d79076534409a882d105e56946bc54d1905e20dcab594d12b4a20a421d87051e4e4e1c41891d70ba61f9480d883b29aa3f6ca808f5d1b2e4a22ab5c829105e5d8c327956b232a536c41884772a21534641d882d069220bc41b87e51e4e20a4382843b20365d8ca68909f2546421c84590211f3a442c16082c31f6a40a48e4825d04ce388c73a945b19a242c472f8ebd10623bc46bb87f90a2a4fdc88d54d1907620b41a4882f106e1f9479388290e0a10ecbb186270e2e472c843908b257e3e7488582c105864724711945b27aa3af4a6894070b963d9493251d7905205c4a808d7728d7501c2e59132a4cb56444184f27905e3c9c41556c7ad8e20ea80dc82f23b220a4417901b24ca51ac41a95a529be20dcbb187db08761c148eb96290b1220c40e39391287236e431285910ba61ec438b94db1e7e367ca048ebf1c3249d2773d3cf22ad476e8ed883aa8d720d441487052ec620ec102843b105a04d484f91d520ba51bc96093f30b224084ad1946b28125c346bb8ee7106d499641a9265105e1f6cbb1901b105210ec31391d92c46174c38295a50e2e4d7c2c491d7284650e4795864b0f623cb46e296cb27a6369a8ecc82927f647649ca5623905a20d441490550e0a1c5cb0388371b3e16244184d9f9076367c09a970d012a4fca6cfcd9f04160824b1195e8ac0f5d8cab7cd690fb64834b125265ab4605c480d9265039a20ec0a183b5106a20a4417956f0e0a569488d87172bd2581ca6f8836aadf05c441d9265076a20a44178835087620b438294350e2e57a4b03956f28dd499641d83b5105220bc41a843b2ec6499441685d30e0a519c1028d7128ce20bc932901b106a44ec3ed93bc9ae320c428a9387106e0d04af882a928e246cc6b896710fc61f7c41a8829105e174c21d87052ec614546b887f92b4a20ec7de856f1ca250dc2ed87852a22169c7618edc9f7b5d8c3fc88351d7a3ef29dec83510521c14417843b1d7e4994414882f106a10ec41685d309fa3f6c41d9467040a4ef44179265105a20d4ad294df10514ef641b95f12c521f346d9513b838e20a4382882d0ba620ec1da843b1aae35546ac83f7227635dc9de8e392812540476393c525fe05240368ff51bda13e4ac15467905e1c5ca335671905e20a441685d3106a10ec8638ea52ce2504c9ce50bb85524f8a932d01b105e506438b97630f6220d44148705107604d41da843b02e250d48ca95e91d36499485d946f106e442c16082c30fca40a494193792c423eb280dc82f105620d4793d76310523c9c6b4864b287152de102923b86b648ea666d4a924d5537ea6f961eae6f442c97c54aba29a3d9e9d093651ecd4a264179763106e1cc48c996c52c3d5876414847110760814ab0961d2ac658448ba9288aeaf2da491990269cb71c1472d552baa56557a93fd3c32abd455e8a89156a8ff20a4416882f2ec6104c3d8872108e220ec10285d30a065804325862323825abca3f824b0442087c93f9756a7a3050c9e85709acd65c228abd15727c252acb43518b905e462caba4d61a24e2efaad2c8290e0a5692b52d7232a52337cb6d96a4a41f483c7b3d58f1ece3582b84ce912e1230d47999736ab2f2d54acb54b5a2063ae2893caa1106233dc7f794e4a3af20a4382882f2ec65cac8eb882f2ec61cfca1c570d855a0aacb865575939a2a2441789b52aea20a2aafd55f22aa455c89394b49d2b54a474a9722a50f55449434ef5a46a43f2707c7eb1c1d55feb9195292afe52a2b00c82926f6587ab84d20f2e11476e09a909f23aa476c15580932c25381641982ad0556388c905570da46a4de29e5cba12e462efc82393e1220e5304748d55f22aa455c7489127a24e563cad893cb2479591e5b4947d249e5b94a6993cf22a2455c74891272b1e4e84b2393e0a95752ac89354c197425c8c5df94c0a3b319343259438ae13455cac79708a2d731249e5916aa513132c9445467905235e43e5864d272557b6414937b2bd9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406c0f683410fde1f64814942328ee3f146f991df24f220a4a038e5f20ca50348e05279846249e28e0ce2d25e9411641d8d75040a5d8cb03882f105220dc3ec8731208a508c79c8809100e47040a1836328da498ca44946b105a580cb0585031f4a3b1496b83f71e1547066ba88312ec620bcb03883710762f848e08fa118462a8481c8f27174626d48958a89229e20a452996a7247247c48989551286a20b451f8e45236a54945aa94112d72434c8e38837105e20a4a1a882d0a06174cb0397630fb220ec6ba90450b2a1cc479c8831284616440e38597040a0d6c68492e71ad23caca5696512cf24f4cb0b935528d1471e61a8d452baa51fc8c54ec5905e5d8c41484351d8a471c7ed5435905e20ec6ba85951062508c2cb88290692590ca1a96ae9a8b44b46a256af90760814bb188290e2e35a4a5691010462368cb578e7ca38320bc2c88acca08b20ac4179763106e165c6ba8d690b2a50e4a569045238220a423887252d5e5d8c313883b040a1ec4a40958728fd35d66ba8589105d35d641d8d7506825d8c31387ef105220c4b5b95fb0e2e499c0a1918f0c9e082c9ca880b1c0a50cc33987c721b9463e41d9267028657ec41896072ec6071cb5b8d75068220bc414918f239647bc7b582ab055a3bac79c8e23101649f4b0980412702527c38b97630c4e20ec6b9855f238a35fc3728f18a1bb157c86e5267abf620c46ba883b1052499c327820b272a2f844058dad22165c348464dad9052499c32793950f8e20a441d92670c9e4e5440582091062082c91a8be12bf65adc6ba932d211a384c09a8dad26f1499eafd8d75105e20ec5f0926722160aac156908d1c4604d49f9526797c25d8c6b48d75105e499c846873f287135169e79529245a3d9a846cb69154242344e6882f151220c4afd89b52256453cb539239147e3514529882d209a3a4c9198f2717465b94a4e94211c8a5adc8c98c25186a35d4bb186272c0e1fbc41d88291e724cb4871880b1012201c2858acd1ff655d4b91952d1dce3a5c8968c4527c245346e083151d2246ec8899598a11b5adc4178597211957eeb5b882f1056165c846d7631ae652b4a7b56b7905e5d8c6a596b70e7e50e2b5bcb69154220bcb038d7510760a84baa83412d6e27345448831105626d4895914f2d4e48e40e397631e56423451f8d4514a620b48268e9324663c9c5d196e5293a50842ca88290ba6391438b8d4b0f62189c3f78f39101620244038acd23165c8ca968e97225a57ecbb1942321f957ee718907f2bf605240a3864f04125a8475c8f2d0ce62f8491a8df727c24f4ca438e1b29e6196455b8b552d0a5664b848c250e96140c3a687770aa641d2846c83b054220c41a09763026a499c846820b04123bd2b5bd7630b2e53dc2ca94ac9aeb20bc2c488371aea464a773cb692e4654b474b912d1dcd35d66ba9763105e0b7c1708d69284650e432596b729ee20aab5bc831038e3cac8004d75906e35d48c9d763105e35a4a1c864b0e621fbc31387b12052447a6bad763106e1cc4418882f0fb235a4a1c864b235e1fbca1187170c4e20ec41487b129ee35d441581c71e5643f49e98e3126aa04d441685d30a063f6c21a91932d6e37cab03c82f0b1220ecb0382a92ec6406c1c987ef03da0d04a3a81431c0650cc92390192ec6189c873911ea8eb406c417883b106251d441694d51052174c0b8960705525d8c1c987ef03da0d0479395ed038e58041028f1d23663fd49048f970292051c74f8595288a20ec80d88312c0e58041a082a91f2e05240a381711d3e3eac1029209105251d4417882d29aa174c8d98ff52ec63c743f787312ac95116a228e112146399408381051ce6399c6788e9d21b620a441685d32ec610d47e0870b25965d44a73932a9f8320ec1028829105a174c0f683412ec63f049b7955d22ea527c8948471281256049d1803f26cd436e3e690daa6cf1894723555d907608144148dff086a3a74aae5601a8ea580441655eda03620bc41d9475105a535441485d32c0e0aa4bb183930fde0d04793882b2bda081478e91b31fea393c238871b2e6237cc30f949b2b5e4f8c9048149028e438c74f87310f921cfcaf7944526ce42e2af6c82b28ea20b4bb187ef105e189cad795eca8eb581ca3a97631a9635e44175607ac0e20ec9c682b52b2220dab03d01b2c0e20c40e3883b271a0b0416192a3105e20b4a6a88290ba605c441b960d1f96052497d8e9f00da3344772882f1052174c41d82b522165d8c3f787d906fa3f6c841947725e53f2e418960710764e3416082c3105e1644a6b560d905a58349738fcb29ad581e951882b2c0e20dc4178829236a51faa0dd58f28354a8e418817110764e3416182c12c0e5d8c41b901b105e20a409a9643286a4a8c71194d728d6427c2c68fb51d3e37dc0368cd11dca41a438594e7208941a680d8831038e20ec1028829047e08c41209611019241a42688ebaa547581c41881711076590c9c6910b106e5c6441494352ec620ac38d97312546581c415871b10764e3488588372c865c64414883102e250d415a8d5909963cf4778837d2bb54a8e8c98df30c3e4d329c6d38d0e2e5d8c31392a30fde20ecb038205106e20bc3d895851052174c41d83f72d5215cc8fd538dac0e475441652a3aec61fbc41d9607040a20dc951835b105a569cbb188370e62) (ReplayFast.packedGroup 6 0x50c8b096ff106e1f64418920b1c620ec41db81132c7615dcb7c96672cf6140c14481cd280e0664a008f0b0a6600d42cb917b2456340467a95bb2a195bb633486550ded5456b648e97177e4f8470d955f27865d1467e9514ac3320eca3e9619249e3d446a293cf2db25b74b768f669d6f20ec04481431d6e20ec41c8089028616448be93b1211220dc3ec858924164ac441d859127622a240da8a3f1d1a453c0d981b9280e5c440a19089106e16245db8aa1184620e4089871716d20d7461b93d117464a545668e31076e0ecc5f085950b2e52b499c95210dee26dc6d08e7716aa48e4afe91f1250e55447a8947d279e34b462293592b523d9c1ce84b527c24f24b5f924f1b793ade41681b52561482e089910b056e4fbc91a920b1d6e0edc9154d2d9ea24f3c0d981b9186e20e42c88acd2e2234b4623924b1fc61e74184901125ca3d6c8dd921728c64f84a954d2d9ea24f3c41d8f6727c2485c5e58bcd19fa1b5469693c9237654c46a25089a76220ec8be871710720d749e88089039a050c2c882a12eaa0d041db83b32112193c10490fb272648d477792bb280e44ac61285030fb216242cb91f903da0a84b6982890112073416482cb1c52440c75c925b00c642fc6779333297947e69ac922b0e8645ec6b18f0aa25720ec9e893b110725d541d98089028616448be82a106ba0d048448209246a3bbc0d98bb7159a2a24b888717076e193c9c989b72256453c0e692bb1cee48e4afe8a3f280e1bdc87d8be11e665b4c0898c371746162489f8aa11b422d549438f51279e3d9c9f092171d2e3cec69491f9291612d4ad44da18cd219743338f2d0c4250e46d084111f9a155c7dd5157a79e485c8ab53b18b1220c276fc6432cda4a846f753d19076050cb8887db27a23b7c1db93b11f864fc441b910b26b94ec6b8893d110763b7c1db85971afb352c88b4ea9a51e56e276fc83b028602242c89260ab5b4a3c7b053d190764f44ad683b7283e396a9e8c83b10720d749e8882d2e221f6c0449295028616445668edf076e0ecc1d885891062044c5448ea90f9e165c9589407036635f4b1d8577221620ec1ae81432dfe081441b87392df247cca004d7d90722edc3ed87cf2216165c2ca8589154226dc73b91f1147e3a3488c94af2aa220c45f0903310760d7461b882d16d257f438b90451afa52b45aa86f728fa4ec434f86c12b2618a4310861b096a42649ad943923e62734b5f8d3d1ac64b0c92793c92d82485c9f08e1b2abe4f0c5df95432a2652a49b98d531dc53b7e2c8883b028602249304e5b9cb611d4a9055ad811220ec0a1859124c13aa6a05883910760edc2c4883102260d740e6871722fa508c2ca85971d5256b4a5693ef0dee3b7c34f86291e294f46044883b028606d495850458e023c5a8ecc597222d35d66ba91d9105d35d66ba8589105d35d66ba883b208a4f44bb188291e325cac6d1901b1aea20ec102952510565d8cb038f1917c21cc4612904506825cdc414972b136a44ac544914f2d4e48e4a4e8aa123e241747228e99227228fc529882d209a3a4ca088831038e20bc2e99629186a40e47938ba316aa5ae48698f5f20ba28fc529882d209a54947498a89154226d4b5391f12256453c91c8e451d322d548698f2717465ae46ba883b040a5d8cb038f1917c21cc461290450682442c78e9441293a44e4a0889cd105e20a42e99629186a40e43f796e92aea3fd42c885971d96354c5668dcd1cf61d6c6238d449ebf3d7c6a295d52316501486f4f5faec631146238f5f062e557278cc82f2ec6581c82e882d0b2a20a42e98d75208a58a43f78f391e325d441fe8f8f1e6e20bc82e882d1e325d44bb185951f1e20a441895251056071c2e98e0d08ee5024a4386631c32540a79bce0d08ee560437594870c4a198c8718f371f4d38364148da31e3335d4b03882f2ec63ce482296290fde55d431387170f6253349968da91f4d55d680d8f27174635d481c8a89154226d4b5391f12256453c91c905d1c8a3a6451f8a53105a4134a928e931062581c4058acd2aea44d4acd8b552d923a5ca4e91392822575489688071012273441797630b2a20a42e990452c5230d441d82051ab25ba41fb8be127c2386c748959920061c5c20595612ad2529467591751e3252b2a92c82f2ec6165ca928d691d9954964da912b1512453cb539239293a2a848f8905d1c8a3a6489c9607105e20b42c88acd2a4a504441484710b2e5d8c2ca85d31aea4114b148c35203607b441d8341040a40e47938ba31e7220244038e0d16aa593cb5c90d317c2520c41484712ec620b44178f3910123834a3f5483984a520c6a295d529522ad455b8627295a1ec4a799480a90720ec1a082052ec63fdc66a94829cdb39b4a55505d95122a844da96a723e244ac8a792391aea4114b039763105e20c4414905d1e72202c56691db2262554441597252a4a50447a59655184a35d441896072ec620bc822905d1e72202c8ed882b159a20ecb148c351e4e2e8c80d8b5520d65ae4869961d29525754b64912d1d2e45348148829105611c4b03882f0b2e201c4048d75208a5d8cb148c35107640e47938ba325ea17745f08d4529d21bfcb8f9008a053586c7fb8f671cda2edc5df5655905235d441896072ec620bc822905d1e72202c8ed882b0e3611c4b98883b040a5954b2181352c52)) (q (ReplayFast.packedGroup 6 0x5c442c488311076050c2c88cc9040a4b4c1db963b036a0d24bb08f892bb2512c3f78838ac774d4441b8589106258ec8be8838aa8b4644754563ba6a220dc41685031076081466483631ed620d42c488310fb6050c2c881132c763dac41a883b25a64d4441b83b70b2e1654aa28ea8ac7720ac044963b241615dcb7c883b1ed620d4415808925a60edc9a88837028616542cb92b12b6a4b546b69400a5a720ec2c488310b22508c96953bba6a220dc7b588350b1220c40e2883b02861c043088643272e4eec1db9044a77720dc41d8591277649a4aa9882ca6a35c4441d935110725d541db91d8aeab1624418883b0b22508c9695533a42e2efc9e793e124fd4d469a8953316aa5c447b5883517c2162441881c515422e8441d81430b222b341ae97551e663ba41db864f04160824b07923525762a244168a3f1d1a58ac8a78bb720664e5487d89b71d1652bc8f8955128424a1cae5921727c2476470d8c3720fa557c61293c329e22efc694948b0b2a4a3a8eccd6923b14d4641d97111ed620d43ed814326a258a49ae883922164fc2b51d2172b774f8483e55339ed620d441d9533076e411283ec83b279e3d9aa99c83b0b1220c42c8942325a55bfe5df91369d6f58fc8274e6d8b2a506289bc83b226e39b2b07c0892812583c41552b99ad23b329e3c08928124f1c4154f6b9ed6071495c88391d6e20ac41d81430b225bfc0da97612a66164441d8f6b2dfe4ae441c81c502860edc934808f20f954ceb1f911d0c9e57649c9c08f25615bfeb8896ff0fb2162495c88391ed6044c0e28eb7105620ec0a18591272654cc20995bb26de5a8c88582b9056e4c0c7db94230b2a165c93092af19ea4ce4a5683b306520c7c23f928f2ba618848e496fd203e3f64127825103164892b51d7111d6e20ac95c88391ed65bfca9995bb26de20ec0a181c508262da42c88acd0b12272cb518a3f1d024464a5795512d324e4c5aa930d2312308c416871b1542044c5f0835d1c620ecc1d8935926b634948db8629284616542cb8f772a4252b46bf89b71de6158474197491f223f7467188390226071461b8cf5176e4d14b0c536f8fb248ac2ca85970e7252b497755bb9ed6523c41d5533a7260a24b7f882d0a063adc415871b2e221f642c492b910723dac08981c510760d740a18591040a332483e83b707660ec4a99910b056e4fbc18f87cf260648ac91a9761263233d4add936f044200bc04f91c91be25a0468b8d130316426c704815f244a18a411c90b704f63ddaa99c83b0286081495c883906ba20b4b7f96f90b223dac664907d076e4e4c8c482890a061f642c48113038a3adc41594230b2a165c99c94ad08fe4a3c8bd9177245641ec8e493591a4a33d41859532a0fb20ec1ae8e31056e41f29c9d1892dfe20b42818eb710563dac3d2939324914626b7f87d90b124ae441c8f6b0226071441d835d1d6e20ac0a196d305424624adf83412eaa3ba4b7983b30c9e082487d95ab272a48d4a04847f22f648ac9289359203a018c69c53c19d222efc18593c0a4931f64827847f08fa16549495393a91e20eaadfd6ff1d6e20acb5686432312165497751899076523c7b556ff90763dac41b96ff231216440da9761257220e475c95beadff164456685891d6e272cb518a3f1d024464a579551257220e441b883b054258ac7b58113038a2f841ae8c371056050cb88871b05125bfc0f697551dd22da4a1083b70c9e082c10490fb1de64e4c91a89b7249216245508eb713963a047b5883b0286164495c883906ba20dc77497112eaa0edc54491f110561c6c3279393136e5bfc779841307665a8cb158acd223252bcaa894211e660a84b698c2502262f8461b90250cba5bf480b8bb70c360bdc8db91bb1d06518c907524996aa4924a058ce1203949265db847f0e365a8c7409119295e554441b8f33184a044c0e294390c42594c7bb84a71f22278cb0c8e832491494641c811310760d740a182a124a252d47745761811a5d829c4c65d1efd3dae2c488309dd33ba441d52b9a5723dac8be8836acd305b491a8eb92cd13dae7b592b91d6e20ac41d859103da0d049c49095076e4912b1ac73f0e824a3c2cb95b8a48b5c443f786271ad256bc88b50959076050c969907d02da05bc84a524d939656744db882b261e4934922963529513dae95c8f6b22fa20da8c4c2ad23113dae7b58eb723d620aa7b5c83b1d6e164495c882b2e223dac1db9160a833165cae65161a09e11fc827847d222d3dae41d836302864b4c7b5816d02de414a95cceb7105620c422587f1269d58d64e5882b1e8e58d495c517dae221f6441d948f2c49483e5b492331076455c5d190330e0245145aa93cf249e3d9cb608dbd27c1455e5b4923310765b947738f512642455ab35c83b2abe59ac61a8f33241d3c867908e8b139a38dc4db50f3947e3a3441696e52b36518c66f96db21e647c275bceb72e2245f46a591612832523c41d51618b2e445a8bec83b28325c4475b814322fa3ce4885873126ba20da8bed48f107534463ec850325421e942cb9292a79320dc0f692e527920e546884eb7811220ec0a18eb7105a06d49584eb79d6e20ec41c8089028616248be883b028620e41ae859101123adc8b096ff106e1f642c48831241638c41db82052cce1c5cb769281280e4ac28bed2b1107608141ae85910112) (ReplayFast.packedGroup 6 0x20ec5f091151b0a44d45df959b208e4f0c9f0941a9b0b294c82691152b3a59348888835174254a4b648e7b1b0a2d52955c5891062071c95592baa29320ec8a4882d10560224ad181c728464aeab1dc5891061452641a9033291e294c4e68fd12c9a2e845668be1209a452454492392bfa5544b1d94af2eba26dcae896bd22225b94b81956f186e4d7c9fd90450b122d545508d2928ae4f8470d955f27862edc5df535f906a58eca57956f186e40cca4789cd2c9a294c7e88acd105620ec8a48a89247257f45d09551209a5d744db95d122225b94b818089252a2f84b3a8a3f222a5c8ca2b93e11c363a442c493c31542459c51f904d14a653acacb968323465ab48f990cca95f58eca4789cd2c9a294c7e88acd1056452454492392bfa20d481994af252a2e845f0935f27f641148ec858916aa30dc55091f1250e5c0c77b93e128ae34a489189b7283e396a9afd63b159a523c52989cd1fa25934415883b22922a2491c95512bfa071c8268717106a40cca578089252a1f6c5d09675147e567488896e52e0616245508d21136e4a142e9937b0e0a10ec72e935f1d4a50e4a7794231c3236dc6dc8eed29b63cb405380a5091a38eca8386971be534866128be1279e413441a903317424454b91945727c23bdc61b97092786459ca7595971b0b5a0c6c28d20ac772b34415883b2292071ca578089076a480c76392ff2c76523c41d88351056347c8038c370b122a845f08ba114a627347e8964d151248e4aa8904d292628fcace91112dca40cc94a975d136e4454b91945727c257f4b818e1b22aa2a84b4194eb22ce2edcad85155a19a565c8b393c322a645a45db9164ac7720ec1da882b038e05c45448835106e30942c4963b186e45544db941f0f96396a8aac8352066523c4e6964d14a63f4491c95fd17425544826882b1076524c51f959d22225b94b818be1279e4a5488a9154ab634f0c8b2916922a5401e2ca8e591ad237bab1dc83b0b2a39647958d6921fa37bcb1d9006a2ab3ccc41d972328ae4f849b293a12b1e4424b43903f189248f49e18bb7177d433628188350f4a1c0430895c5219945262c48830a2a720ec8a9914922aa56c4884968722d640fa88ccc371ded52be41594af159a523c52989cd1fa25934415883b106a02247458a8924725544afe88391e5635a48198c35252a2e845f0904d223247649fd8807101259d451f959d22225b94b818f6314a6567441c86271ad235cc38b87b1106a1f6c88a89b7250a10ec8638dc70d8a3c8c5508f4729524dcca138fd29ec7483461293cf106e2da4b91945727c241f47488c45188e4f0c3c88317062a459c9728f632a2610547bc8b54a95f4dc44164f238b363c8a88cc8391ad23964a1c4e8b8b1220c2aaac83b026a57e4aaa5371811220ec2c48831038e5986a1192baa63b20b40da931d2cc24dc27f6c04327153726a8d8dc91fd9338ea8d84390d9600bc97551799be649548bc50d9851e0d341d790d89d0b15cc742508fa92e559c758908eaa472a844188a53105a28fca91959d19c55606ac094da9eaf3d5c41a54d7819a423ab58c3b52d62535ab31c20502e20a241da80891f46071c96391d124065a240dc966325fe4bec0f08221043e00d4989508f805e09248474da58ade3694b198dda9ed72b34a548a891e8d5c461148d0ea6a308141a0969f106a5584a4b94b32376407c7c286c7239245d43ed8f7aa7772a247225715ae2a20d2aecd6c928ad4e4e5508a8923e158ee6fb8eb8a75b20ac20987210c9e4b8c9d4861d20b5359609a83b52aaa02346b252818cca4a02825c4071e1935369d48413204235348255555876a5552889d1152226544c9d6938ea32f2e8cb0c5403a872500c8cb5761a09e11f441692a1106e1f6428187a50b2a4a4aae2d5c51059332638b86430e021bda77bc837184a3ccc83e4ccd881a3ad2a3cc82b0e4251e2b47d3cf242e4f8483e8e912d1e4f0c7a38cccac1352a4b4ed5d52d9244b4b4e55178f4a45ec8f983f52a2d496640593fb2676508ca1e882b0112071cb3a968925020fd4a1c543d8b2e57baa6cd57b2ba956b622391f2ab8b0fecae24f578e023d5a91bc701246e56b2b4ed22d20f9361638b86430c4e1ec491b85950fde35a4a848def1d7a3614b4e50f1ad8243c4a6c4d878b2a1c046c38597287945c63ed84390b2e45c2b8dc1c7174620d46128837107230dc7998d4524063b1c0a492b899fb55249914f3b85423cec67e971b24b13cd6415871b208611047aa8edd0d9e366436b8f351e7a15ac288928ea0a7051c97d90531bf60794b0495eeacb33cec67e9658a55b20e43f787b10c4e4ab4ad7850b1ded332ea9490f12d9147760da813523ba332c7b282ab1f6d4ae61c98e9f2cb5595e529882d147e4134b2b8f46a8374e84a0d56cd8a2a5b3495c932caa475934529882d147e4134ace9522a2fb34a45df548f8b1220c40e2883b02861644a47917d107233240da97612c764e4caec4cc9a2fa30dca478cc916d24eec5aa9351184620dcb888f491ed620d45f0858910622a845d08591159a20b451f8e8d176e40cc38b85950b2e396ca568fff136e53c49478e8b10562734a459119295e2a2489f9295200a39ac9cc8daf1a525d5ca99563b8c9e082c104960f25a748d495d517da6a220dc2c4917d1061523e2c48831291e20ea664d351106e))) (q (q (ReplayFast.packedGroup 6 0x3854972951322ce4f0c8a99169176e4592b8cc62929294ebe9d7864b0c9a50e29d7c83b1d165554716948f25564ebc7a6883905425d4c09a814702920d042c48835159a38dc4db96a72e324e4c9e587af2602082491a8fb70b2a2a8441a8e37136e523c5448e2d2d12294cb538d9d2aa2413451f912520a22e84b728f492e0e3d3461b88390bd22f847ab8bb72066572c90b93e1220e3bdc74895cf22fa4f0a9e5d48f25564ebc7a697190b2a523c41d883525563a2c9d795551c5a20e4150975308261c8433b86731b7e2e84566858914a638dc4db96a71b3a55448268135147e449482896e51e925c1c61b8aa117c22a247228bb720663c1cae591a9256a2d549b994a9279545f65aa917caea720ec9f190ffa1fe4e0ab8cd5550b2a4aac39087cb0f8a3ffc75484b32ca5432669181e321913d3639084130b2a1ec47f994ad1aa219cc95a8f4caaab165caaa8595295955562ca8f49159a1624a478a53106a4aac71b89b72d4e3674aa897071d165554b8c8c371ab635547cf8d5d26e65d4c550904d174220ec5f0917116aa33f409a8a3f27264494a3192871ed65c0c5db93ca99fb2da45668589291e294cb538d9d2aa25554955883522e22d54a3e8f492e0e20ec745971910720a846ad8d551f3e35749b993052ea62a845d093e30416082491a938319fa2a240e38a3f272643cc4e58f4528c65c0c6905719aa1e20d2aaac59517422b342c4948f14a620ec95584130e424ebcaaa88390542436409a8a3f1d1a59cc6ce9551209a20d41a097532e324c043278e37136e449482896e51e925c1c9c98e8b106a4aac61b8839275e1624550841317422b345f08bb72066572c90b93e11c363bdc74894f1278646a45df8b55151234a27abca3f291e294c41a8e37136e44945b4904d0fb62e845f08d5f1ab25b6c7cf97031eae4f8470d8ef71d225b4430793c316aa493ca9491672a263af47bd86fb0e063f4ca4294a89eaf20d46af8d591f3e5b6c5d094572a523d5cb7757198e42104c7f08595295955562ca87b11b1352b47f057538b2e4aac9d787211d1620d4ba987cb0f9a16543e28ea9295a1bdc91f8d89107639641d082a9291e104c902902124aa15b470990f50c5243ac34e8f80a1b338c49f190210c9e3f82a60cbb729815d4e8038838a75f165c29792ff10764aac390841323e652b4aac8839054238c48108f069d0b52b474292b50cde1ce49d74f458e42104c6c894791e8a5d4c94756d1a95a104c28188350fb61e9495091a1235257148bd96d09d1716244185721907604d4b908839054238c4b168e9b237219dc7868dbf0a12416a8a4c6432a694aae41d882b01124aac41a903310764524102948f14a627347e8964d1056022494a8ba1159a3d245f08e8b21b25a440e38a8924725544aaa971918465c5461b85892cc228fca9194111f663d24a478a531fa2593454492392aa25044611904d106a40cc41d820520721f6c5d08be10a6614bca6f89b7222a44d4acd970323462d54b64945727c258dc83e4fb3a19a2d54b5c97031f6641f49f08bb7242d4aae955882c9f6720d43ed9637a68a553c21c86cb2c6e00bc1248fb32a19468e28188350fb6468c6a75661acc220ea866c8352346433477d87392a2d5c56aaa8e8b2ade20d2b8cd5551d1620d48a496292ade20e2aaacacd291e294c4e68fd12c9a20ac41d90d9151248e4aa881c722925a447458503209a20d4819820501124a543ed8ba11e922f841da9555240605c49538a3f25fe5a24ace911128225c6461197152e32308c7a48acd291e294c4e68fd12c9a20ac41d90d9151248e4aa8904d01120ed4aaa8a3f2b3a4444a0881c702e25a2490192ff254e3a2c2818835206645241029039252a1f6c5d08be10e623e843f7942f16aa5ae4b8193cf0b122a845db921727c239749b289b7208e30d41ad9209056a585c7ef86cb270a1d9c6c686baae2b20e461b920906965c54a0091fd1c9a26dc2bb8f57222a535c5aa91352baa5b24aa796b9228e515c9e793e122a24e84ac791092d0e40fca2f8bb7177d397641a87db0e0a3974b8a80a5014e0d2c10c57199e922b34a478a53139a3f44b26882b1076436454492392aa2413404483b52aaa28fcace91112822071c0b8968924064bfc7458503106a40cc8a4820520724a543ed8ba117c258a4a388839186a1cc4b8c8bb7219a572c5aa96b9242e4f8470d858915424a0c4db8d85177e4f0c8a9916922ca4d448015283906a1c147fa9282a1b316244184e8ba91e413441a903310764524102903914a627347e8964d10564a543ed8ba1159a3d2441b8c252c520d049b88839186a28fcace91632aa23a2cb488a892222504486c8ce3250a452441b96292a794a165508bb72b962f849e78a532b3a4134b2691111fa2458caa88595106a40cc5d0907d22a24f848239217136e5ae49428b550c06190cac04ce3906a338c68d553dad9a20e286ccf49159a523c82689cd2c9a294c7e888351056452441b9371147e56748b1955110763a2c54491112822071cb489629186a20e41a08c252066081481c8089252a1f6c5d08be1076a0aa486c9471254e46cc1b0953d106e4524b1496cd107154f65508bb72b964f3ca9e8dc9105554f68a89047136e4a143828e5d2e2a029405386632a79411e529959d209a59348888fd122c6554441a90331742) (ReplayFast.packedGroup 6 0x20ec09a95f923a94d368838e90abe3051ca4782052be2393c15487310b2a410c92a8df31c5a361c86492fb1f6e37dc8339689280251243a4874d1bde4d346dd9486a42345d480f91c91b29451e8a3952920fa40cc90850c9868208140f190c9044e407a91bd2370c961934a1c5237a46e140c9558721107638541028e8b106a1f6c67588392c524b049dc94a106960c846e18efb1fbe466c68092a5239236c433794951c2a20ec9558e8b246e33ac102883925820d6c9dc94a106960c8497f8dc32c5220d477d85031fbe1f6c8cd92a51a0247246d8872124aa585c2e785d52e221ebc3da88351d82377473c57118dea11fca1c4db1a91e4bfc28184131b625c446aa85970b2a4a62b88d2551be641e41f79438a5331c84102928f1bde4af494b92e1006a4a64b888e3a9b874aac390873b0e724a3c3e386ec9cf320d441d8e150a060d2c83a85cf1cf152862ca8e8b107638541028ceb10720d6cb1e8e57056e3edc9dc8149246a4fbc6fb92372c5220d48858efb291e4bfc61b850329424aac39087db159a370c3da87af2d8a59f497f88350fb638b40e38f45032a3a14755860f235e1e5c6e78f7b283a4a3c76094411c6559f6b448a892cfa390c96f93851b2616cc7604e43906a38dc4db883b040a4b04a478aa11c8a2e84b148e5722163bec5aa904d2d4e294c7218a3f224a458caa891112d721f6c3908df72d8a3d249868c2317c259046af8d592c16373c7cf92c90f465474b8186fb20fa3f4c9f094a92bb15906b148e5722163bec5aa948f209a38dc4db96a714a6390c41d8205258228fc89291632aa24444b5c8aa11bee3d249868c2317c259026e1cacd291e413441a92ab1c6e26dcb538a531c8620ec70a820519d620e49608a3f224a458caa88f49246e58a48858efb16aa4c349dc814927de37dc97f8c23186e140ca50872108261f6c5d08be11b862a24b3e911115425ae4b20544189be52fa755d2551be636a472956c5a0e25b148e4928f1bde4af4a4c9296ac832edc81994f11ea24ad49b9968e9b87183c7f490711b8619fa9dcc83b1c2a08141ad963d258258a491b85031d164aac41a87db257e5224718910b056e3f7c8cd92a51f6e3d94a038d1f23e64ee47a2964099d748dca50956f106948de91b864b0c9a50e291bc8352556385441b96291072165491b883b040a0d04390841319d60d0439082050e7e3aaca209737251e08c4a9c92bd03c6469497d80351bee4a5c7664ceb9ad2189c675943921d6092ca6454a1a942192c3269438a94320ec9558e15106a3a2ca509307040a20e47be835b106e0ad496083a10a0605c4390948f08261f6c9e69633106e140c3ed883910760ad46b78721279a466c1ad820524324b041d084131c5a46b477c866f292a585c2e785d51cf21f0cab98f08ac6758cc39087c5247d58ceb0b96330b9e1754b448e790f86583ab19c8370a0620e46b7919b10760d6c10292192c7a4b0492a96172c665a24b4d8fb69df338b42098f0d1df2384c92a971925394c1e41a92ab1c2a528441b91911ad250e2a50c83b040a0d04b1482a928e220e47cb823d0462165491b81492192407ca5091c91bee35a48804e159c2a192c32694389c2b4aac39088351c2a4fec98386ed08fe53c4a1c5307a60e192c3269438a60f20eca478a5325561c8441a8e1527f64ff44db8e432d4e4cbc7458ba1159a2f84a9a8b55260e20e461b8a89247257f42c48aa123e24a1c81997031dee4f845db9216a60f1c8498385952ab23aa270ac5971c2940f6767927320b5385670a864b0c9a50e27e3c64f1f8e3cbc8cd92552079385670a8c23106e16245508b691d16523c82692ab106a1f6c5d0883b159a3d245f08a531c6e26dcb538d9d2aa25c1c9d795551ab635546ae91a11f3e4dcc5aa8f451ed653dc9554f6b907230dc87f8a3f27264494a3192871ed65c0cb9193cf28ae4f847488f6727863c7ca8c4f459c5a071c2ca8f44aaab4ebc7a48acd0b12523c5298835255638dc4db96a71b3a5544b838e151d1641345f08f4d107230dcaaa9171291e294c5f08acd0b12385441a92ab1c6e26dcb538f491b3a5544b8393af1e9a30dcaaa8e8b1076071c4e58595298204d4a9190cca9831654955948f14a62f8456685891c2a20d471b89b72d4e3d246ce95512e0e4ebc7a68c372aaa104c716920520423a2c0e389cb111a20e4611883715422da45d0883b1c62442c15b82b91df64c8c5aa8a3f2726548c544947d224a4a1c9278d29228e40cca789457279e4ad49f092c91ecd45c687f8a3f224a41442ca9551219943fe41d813521fe4b02866cc23106e2e8441a8bb729e2433495a8b552592591aaaac837106a53c48f953af9c2a20dc41a92ab0f961654a788ea89e9b1c847a6955923e538562cb8e150c961934a1c4e158b2a38547a48acd0b12523c5298835255638dc4db96a71b3a5544b8393af1aba35549b98d5b1f3e5554716883b15423a2c8268ba117c245c45aa9423270604d451f9393224a3daca3192872e465c0ca2b93e1220e53dc61b94c11d2138562ca883525564ebc71b89b70e4245c45aa950f1c2a18a4a4a4e15986e2f845d08acd0b12523c52996a71b3a55446ae8d5526e620ecaaa8e2d1d1605c49c181352726518cb728f492e0e2da49198835209a2a8451f91251ab63daca9691471f3e5c8ca2b93e1220e)) (q (ReplayFast.packedGroup 6 0x193c105960f2a6a3dfcb3686ed1d461a9423f8df922f6574a754cea9266a099c855960f0c961934a1c546f9a3a1c842099371107604d41a4803325560a24a378d1d0e42523c20993710fb620ec09a81b525560a24327820b041238dc6769191057238c481091b924be36fcaa280892812583c9cb880710121a9437d86a90b1220c487f92351c5a4c2498b905b1b5636d43e3964b2695551641d81351c5551be960908b28de20e481094c51c1e1624aa28e1501120234a04808f1062201c7b08135036a50bc99a9669239241949a38e2d2b813d869788d07237e1c047b05191907606d409a92ab051234743278e3719da37e4104820b0e42523c2099371006620e48c892e3251e1874a6280891eda20c4a2c92351f9e4194716903c9edb20e43d887310bc61fc47b693aca98b20ecb3a85891061347641d882b0112162441881c728464aea9b8c03325560a24a47883726e23474a62900d27f639b268ec83700660a2441d87211a3a4fec9fe95dd27f600cc0da82890c9e0ca4b07945d2155577675491849a3b20dc41d8135006606d4144962d1c2a193c68e88372c5a20ecb6981ed026a0d2401981b50512193c71b93a919da0ab407c95dd1c62517478281571a7e352469b90ab1a2a15dc6728d19272e05a4380816b297239bc1268697049e3fc4b1c8d469a3b38dca618ceca6e34dc4415500d907616248ee88309d53190ca9a4e15a30a3ee432186872751517641b81ed0692018c134945d1d714aae41d8835255638544168033069204d49788ea927f640347cb96430b12341c418967528123edc68e90231ec254e2806d00d22ea4aac390948f082620d470a8d651d524fecad18c231012201c41d882d069200cc978910f026a06d452087db17422b345f08a532ade20e461b8e9b1c6e3c844db9571224a58ec6838d0525ba38c4544913320ca50249cb9021247257f4716870129ea554491094bf16aa450c72491112c8d58ee70a882d1d524fecab7883910764b041048fb72cea58eaab7d175106a55bc6b254598f62193c1048ecf246a4194716945920b5568e41d882d026a530cad193e52ce940368ba92ab0e42523c2098ea927f6359441d8e15105a0d2401992f1026a06d4520883517422b345f08a530e761cc439c900d2c9220e461b928f0c9e46e492f95e91c6e3c8495e8dbf0e0226dcab88b55224a555c41d882d026a06d4aa083490066530c82b93e52dc5555e6118ced1a0a4b74544913320ca48e4afe955123ca38b4550905b23e2492caab9647976e591a676c20900663ae46769322a2eb1f2c75455f990760ed4afc4ea99aca4aac41a85970b2a3aa4a5694f0aa8b165c2ca95449acb20ec70a882d026a20dca618d6527f64f94b3a95a29acb38544168837298635940da883b026a55041a48a41255620d43ed8acd1e92523c8ba8dff0b2e519471382051d3a45cc6ca8f7f0b2a47247c7901e9c4f294c5448e27106a1f6c5f08b690e4245049fe89b72d4e449491c9551227e20d45f09635107230dc8a48b5528fa451a89fce870b2a44fcae68ea9295a555c5aa955921a620e461b9146a2eb3854416883729863594a4781b5107604d4019954125562b348ba9629107258d479c517594a62a247138837107620b409a8349148220d43ed8be116d21c849fe89b72d4e449491c95512bfa45d4aa88b69174220d45f09635107230dc8a48b5528fa451c66f96db28c246eca9393b72d7a4444b6b924f2e06162477b8aa127c255fca2b51759d0e165c2ca913f2b9a3ffc75494ad2aae2d54a0495590dee434c41c8c3722ea451c66f9092a7cb20ec046808f27c9451e41b8f33184a451c9279111205a518c8f885891541359641d82a91ac938569558e15246e4fec41a85970b2a3aa4a5694f09fc731146238fe326ee0c1c9b595bc9c2b20ec91b93fb1c2a081495588350fb620dc1a0962910721654a0c95b91aaa37fc6ae9673106a56e421c883b1c2a20dc1a082050fb600cc36592eaace759cc6228c471fee0c5c12492111f0956e641a92371c2a20dcb1488390b2a4fec95585972b7258d4af18ea8ab7320d491b948f1c2a20dcb1488390b2a4fec95585972b72562441d9237265e4fec70a88372c5220e42cb8533222d5626ac4948f0f62393aac4cdf32bd617a42ee9673188a311cac4878d1d8252b47bf5673959a20d441d9237265e4fec70a88372c521624a478a53147e3a34b398d9d2aa21654955941916aa08141a0969f23764e4ca3190d31e924c345508597186a309481c8be1228e57549d28dbaab73523c92a8835107648dc9fd8e15106e58a441c94230b2a4aaca0c8341110e08140da80332b7220d441b96291072165441d83410b2e14cc88055b9ab7237cc20395eb1c5a3bb4b1f808d011e1ec47c58e13236237ec0f194292872407cb2283ef049612bc86251018e4252b488086f72392408aadcd48f106e58a441c85950b2e104cadc92731c5a58fa8a3cba12b36451c41a4eaf8e621f6c2818eaf291e495441d820506b6395c95f963d056e0b7c170814925f63edc91a91d50e621f6c2818eaf1aae142c9ea877f2166181c9aa94391bb633328eacdf32bd638b4b3c96891de240c48ea86251dad36eea5489b727754756a2494389e3b05c441d8205291e38049ea8e4f2392408478e901f210e0b0416183831d3a4bec7db9212abf3) (ReplayFast.packedGroup 6 0x8ccb0882231e224f7c6c14f4b9e964cd47d781e100ca3b5405a84d1297e4c6c71692d310614246848820519f242a29b8c83b1c5604d41a48205255606d49b8962d07660ec474e8f8929224cbc9fd8033051259a474388311f72018c750816f016a11c495d84d11c5a52fa7dcd2ab036a20ec1a4962d27f64cbc715813526e20ecc1d882051d3a3ee491d883b026a0d241028f891e7220e27dcce2b255606d4019883b069258b409a937107660ec41028e9d1f120a247dc823327153ee61a48fb92c225bec1114e878fb23a1ab34c5892cd220c274ec033051220dc74e8fb919b6019486880dd0169524641d882b0b1220c4a1194909d3b20dc0f68fb91d3a03f40ab81631a2a428495b4e2b907658b499793fb026a0d2401981b525560a247158089011a502404781a1033a20ac209872125e202244158413011e5024046883b27f60d241448edf27de3eec9fd883b281243ea7ddd2f920423eec8df8df90b2e4ce276fd48f011220ac20981a1011e023441d932f27f604d401981b5051220e43d88d510b2a3b7c8df91b10e623ce2978d54121224bc47cb883b27f643ea7cbcf9710760d248248e149f2f20dc3ec8f9727de4be48108fbb237e4da46fc8d0300ca4c9c6f194bb26de33d26f1cde329964c6c6795327a3ca20c27cbc8390e623ce2715c83b2c5a4fec09a8349006606d49558289291e38ac7cb8721264e4414aa0909125e25b347a58471230a4da481d80651daa02d407093171c5a4aec0b68eb71cc6456473056cd90760d24019910525e2443c09a81b521225504b66906f1c563e5c993872108261f64b1693fb25560a2485493df263a33943218d831be2088c3438d2b1d9e497c6a68ee9221645fc77954bb9056104c2f194bb27393eee3908fbb1e1d385670a902125f146c6669859508261ec46a88edf069220dc0f68e1501f241248d894b90c9e055c6938ce92cda37fc7a65105ad9a41bc7158f970a061c8420987d9107658b49fd8135255616542cb94ad220a20ec3d292a125264e2492f921ea20b4cd48e4917725dd59a641d942329213ade0b78135036a4e2c75b9668a64f16244184f97907620ac7cb942329213e5e2c488309c5741bcb66962d27f64aac7158f971076082410592350c9e59b42098349006606d41448e55272a11fc750940322f63ae42ca9439264e574c31091c9220a5bf27cbc589106138ae41d8209041620ac7158589106141beb66883b2c5a4cbc9fd88390e623ce2b66c83b2c5a4cbc9fd9371026a00cc9558289159a20dcb66906f2d9a104c41b803325560a243d88e150c9e56ca837c839186e41bc5448837174620ec1a48033036a0a24a47864f041608247cb89cb1fa2278c9da92db237a469a7e8cfd1273e4e54750506fa43e408470a51a79d42469ab66d2ab106e20ecb1683b127f604d41a48033036a0a2441596cd05423e5c90f906f2e9e47fc85495f71f315b36415883b2d9a508ca4856cd90725b344184fd194a63f44b2692392aa257f441b8f33184a2da441d8be110622a7c81b91f128c648ccb728ee7295253ec9ca89b69f2f0d2414481b500663b54327820b04123e5c66791a7272a47fa7cbc64f1d724e547504e2ba46a5242b9fcdf72e7e3a82b16c83b026a0d24955962d1c563e5cb21900d298a20ec09a8349040a3e240468205026a0d2401981b5051208c4120961126fe088c9be91c91a0e554c9a14e2bac5a1f649b88ba3107604d41a48033036a4aac1448acd1e922f84a478a5316d238ac044808d2812023c41589cb08261c84b26907125823a6c9f782091d7238c4810835506b2497c8dc8dbf0c5253844188aa11b3a552487f92e3022248d4aa88c231c5a070461b90c115125c1c9118d8b298e416c88791f11de2450cb41924b28c648ccb728da9221e20c40889453279a461c1d0879f210a50949a58d4123923c4c4224da99dce52a47a3959d14823c3429d8da9282e1f1c83d50719c5602244158721291e023ca04962d107604d41a48033036a4aac41c858910624b8c84590711c5a508c9c15071851200cc3d880891056385470787310e42104ca0487d9026a06d4a5f8d8b20e21c848ce8e7ea0e346fc99a8d0723924d0c838942d2a7550f6aa986052879538641585e320b6142478694e10ac94b8e41584130c9e082497192350c3a4194a2c8e2d207a3f3a715c83b026a38aa9ced4ff093212549ce95052a9957de1ca95f6ac5b20dc8068837107604d41a48033036a4aac144948f2c5a347420987211c2a193c1058209275219cc6df95f901120234a0493e5298603e40ab97210416104cb8b945910615c8641c939f1062178cb9055f9907604d47154d1d907604d441580891c554dc641d813500664aac14493711a3a0814afc8589106247749fd85970b2a508ca48882b2b9a4cd41339311011a023c7e1923b10714c46a48882b036a4c4485551dd9a3a4dc4afc8589106220ec09a8349040a3e243ed8033036a4aac1448f972c864774960967520420d8441c8089011a5024047882b1c1e3f0c40394ed026a0d241028f8900661c04308942f25e2443c7388653278d53b6b089335237e59a412291c904ca341c83294ed27ba4d0c0ab8e2d1f7e1c6c68093472b16382c3d08de71d8247a268ed371006606d4955828910763474390946f27f64ff475493fb0e424ff41a48033036a)))) (q (q (q (ReplayFast.packedGroup 6 0x58b4416948f265e202440393fb107608241058a53147e3a34826966525562b344188aa11b3a48d48e896131eca5544a189383139606e40e495230c9e20eca4794f710723ae46fb94c7204238c415a948f08261c8441d820b041248d432794f710723ae46fb94c7204238c47038bb7186e2da49198a8914a6272cace8f492e0e2f8482c864f291e53dc61b883914a656748268a891e8e1c842098b6910762f841508f3b1c62408492f91b91e0e36fcab494a91db254b48968bb7242e4f848838e9127862efcb5294e5174638dc68f89b723e653ac98290d8a0b3308c8ab8ba31c6e40cc92697571db25a8a703cc451c92381c16d82dd20b215c4725944ea98f1c842098f0723e6531c23f94389d73193ca7b88390e42104c41d820b1d724fbc6fc8e3120423c1c94794c72b5a488a997c83b0412082c3278b69291e294cb168a3f1d1a20b4826966525562b347a48be1265e3d042c488311542367491a95512e0e38d4443814725f6018c87d939529ee11fc4db8839224a414491994032cd64ae4bb08e9f1c82308c5aa8a891de2493c7a390f1225a4f3cb3694f1287159b65298a8916d2493c4e594f7186e41341448595174659b48bd9395136e2edc390883b17c24bbcae996511eea472485a827f0db654fc7a75403906220ec10492fb0c9e53dc41c936f2cda43ec23f917b186e4e547798bb700c60c9c19592ff1e925c1c1059235105a140c3908413113e2da41448be128065d94a258b550b2a50e43f695d329e218848e48ba31e5a375c6e88ed11c76472441c92ff106220b4281874d1e16489c726962f042e06541298ff9021a407271dcc232c323114623924b06161d1c7fc92271c7538d67a48acd291e294cb168a3f1d1a20b482696650b123674aa8970715423d04281864f265e59b4390841316d24aac144883b17c243ec779939529ee11fc4db8839186e45ec8929051246638d4997864f29ee20e441d90fb08fe104c1da82b51c62408478394389c6b500cbb2944b16aa1654a1c87ed249e574ca78862123922e8c7968dd72dca37448968ed11c6a58b4416864f0e42523c209883b21f611fcb3694390c42375c8bd944b0fda5d947798f2d1ba23b44a788ba30b2a574c8e48b6929ee500c5aa924f186e4e544db8503113e4aac1448acd17c21d346c08f0b006a085c129961b176e485c9f091072abe4f0c5df93bb199538d66118bb72c323114623924b06161d1c7fc8e351e153d06997883b0412082c327962d147e20b49558acd291e294c41b8c251e82221c0a392fb0b1220c491a8bb721f63bcc9ca94f7136e20e461b91251e664ae4ad9948f14a658b451f8e8d105a4134b328acd20a23d246ce95512e0e4aac4188bb715422f840e384b50956496cb448cef1512483c8ab8cdf2db25b74b6d8ba32cee53f435496cb219d56ce54495b29e834aac41b932f0c9e58b451f882d159a523c5298f410b123bcc9ca94f7136e20e461b91251e6634eca478a532c5a28fc746882d209a59945669051106e3ccc41d82a11e923674aa89707154220c495596d303da3094104820b113e2f84b09954707662a240d98bb72ab6483a69dcbb7151256ce4e58b69291e294c746904d2cca3674aa889b7224a41449198f492e0e2a844188c2517c2493490791571db254b466f96db174644b4a9f91d89c6b00d471d4f41882620ec105864f076a3d041548e3120423c3471a883121f656cc7838839251e37e495c4e358a1e38d4977532f90760824105864f16d2523c529962d147e3a34416904d2cca55c45668f4917c220ac4e692952b3a458caa89707265e1f642818d3b110e59ac2c488311542548c91a81c724665a245448bb71e8e1c5c77993952c4a5bb44db8c3716aa565cabd924f224e3b6499f4d3bac5a20b499785030fb23d24566948f209a294c51f8e8d2cca55c44e6959d22c65544b83882b252a20ec104820b0c9e2da45f08d3b0b1220c455095232a8e48cc54494071e8e1c5c77993952c4a5bb44db8c3716aa565cabd924f224e3b648968e9727c2441caaf9745176e2efa99fd12d233f3a5c5df93e12e8a5146883955eacd74aac41d8209028e5ac42c488309a7720ac41d83b527e54cbe7a48acd291e58b4416904d14a628fc74696652ae22734ace91632aa25c1c41592951076193c5b492ab17c220dc612932f1a7616244188aa12a4648cc5448bb7272a26dcabd8ed92a5a44b49e791d917465c8c74b8bbf27c259acacc93c328a253aa997cc25106e3d24566948f2c5a20b48268a53147e3a34b329571139a56748b195512e0e20ac94a883b0c9e2da45f0932f0b1220c4550952324662a2438b9395136e445476c952d225a4f3c8ec8ba32e463a5c9f0966b2b3253acacb8ab5156e5a0ca5990250b7a467c99f8cc89a77082497d8063028e082c1448d3b2d623a7cabb93eb106243b43668ef10e2e4f62664cc371a894766ace8aa11e8e2f848ec8cc9107230dc5aa8ef7224e48b2b76d6ed0cce3c2aaa3d2352a8d446688c8838a65f20ec41583b527e558b6955883b069204d4b1693fb265e38ac102949101120234a04808f1056413c7c494b71e7220e2a48c83b1c5658b4955949126e25502a5bd4b71075413e1028033051220dc8279184aa830a240da8033069204d4aa0909108e2081420987211e96081409a8349006606d4144938b2536) (ReplayFast.packedGroup 6 0x5994ab889cd2b3a458caa8952324662a847a4970710564a549fd8be10f82372c30d92fca0c341847f552fd8c42189ca1c8c3726f651244db93732af653ac73d8de929ca534c9a6ce97177e4f84ba2934c9b9720ac41881c7105a3cb435b86c12452372c6ea8e691fae4954ae784531072394c974940122b63f946bd87a10d320e741d1825125f941662c4883b0412416419581470e424cbc404880727f6082c44f864f291e294cb168a3f1d1a20b4826966525562b347a4883115424e4c6ce92352aa22edcb8394f7107230dcb9f883725723c347169689151238bc544883b028e4aac327820925f653dc41c93fb041620dc95c8df7064e0cac97f962d159a523c2ee8c25106e193ca7b8c3710723d24b838bb70e422024403882d0b2a1f049d488d90b2a523c2ee864f29ee20e479981ed186e3d24b838bb70e42104c41d889f16d228fc416828917c2294c6e5956928c6375c3148621213250e48d48fe7251e0be417d929716aa26dcaf480352c3244946e8920f042e3e448e792e50d2a40526ebc721082635fc6eb8f810aba15546ea90ef1f2a35ec6ef8de121c14ea65bf93a91e5a1ebc30d86212be64ad49b997569e1b416456692ab2c5a193c41d889f265e0cac193820925f6523c5298a3f1d1a20b482696652726082c41892352e7e051ca7b883927f620dc95c948f105a201c40492ff10623c34a7b8839106e3ccc0f68c25186e3d245298a3f1d1a4134b328d9d2aa25c1c5db80631bee1c845b4828917c216543e387c11da6165441c84130c5218848f0909928720be49684ed39e5a48a47c086b71b9655a492a8ef128c63b4c7648e3f240a4a5c83c95d32c621a848cb4e2fa21e13f47178f0505f24b946b5975726da47dc8dd575796d22f84a3192332eae3bdc9f092171db25b04a54924f2cae2d5271fd2ff032a501c418882d0cda372c91486b724aa3bc47298e3f1d5a3f94128824f2296063c1d192249d9330945b4910f09fa430c764825f16aa465ab9fd32f0f964cbc9fd88312e7e38b4544962d105a20ec1058209246a419ca4792ab20b2294c51f8e8d209a59949c98acd27f620b441d820b041220c491a8e2d2d12523c2ee85030fb2193c97d94f7186e3d245298a3f1d1a4134b328d9d2aa25c1c5db8aa11bee4bfc39084131012201c5b48be10b2a1f1c3e094f50b2a06e4327948f04124bec41894f71072082c91a80631bee0c9c19592ff0e42104c44f882d051207b47ec81b91c5a20b428187d91072082c1048831246a227c3278555243a50048778e3f1e5a1d3431495d3213a42649ed82f905ee4e6c6988ce71d6209541d18eff1e620a5c39382949fb34ea43398f070c5250e47f391a921324a5c9ed82f9006a4e6c10b83a31fb23fe2a7acc2329ea308c416883b0416082441892351c5a5a24a4785dd0a061f6432792fb29ee30dc41c8f4914a628fc746904d2cca3674aa89707176e2a846fb92ff0e42227c5b4828917c21ebc2aa95f321de510c5aa947d23ce20b4281866d1fd238846bd92291f0247246f98dd52c9643a28f3cb7f1e5a451430d8621256a3f9c9479373136e57a4a3191251c8a493c90790f124965a3c8f38ba2a9eb4ea4a7a8f072ad23f9c94791a928c626dcaf48b552466493c7228dd121e252a4b7394d32d3a3da483e4fd99fb2470c6d2573fa65e1f2ca47962d105a193c99788071012416497f883b06560c9c9558f0d14a628fc746904d2cca4e4c5668a892e7e417a7eec4411fba1afa82fcc230c9e523c41d820925f653dc61b8f4914a628fc746882d209a59946ce95512e0e2edc55080631bee4bfc390841305122f842ca905f0f821f1c611948f105a193c403880925fe20ec195832704124bec4188f0d0a061f64a7b8c3710723d245298a3f1d1a4134b328d9d2aa25c1c5db820b246a2a840318721113e0a245f0866d1fd248a47c0956924aa3754a318e13105a19b4914948f0a063fa492a92ff280e388487791c91af63aac8744e13a40a43bc94b85d30b9e48344db96e7174644948ab505f96fe3cb430d862128724ad47f3928f252e4f6c9b989b72bd2417ca319125241e494e22092c8a40b58bc24b94fe9e1b104c8d694f70e4219cc786920524a618a470984411e525a3487a573fa55607b4b16864f1076082482c92fb106253dc41c820b246a018c193832b265e4fec44f82892e7e071c963925b19de1f6432794f7107220c497f87211012201c41687c11c423cb4314862121323ec49689438ae7f20ec955962d20b2082497d8831041648d4193832b265e227cb9f52d185ee3ac49ed9296ae7f07b441685030fb2193c41894f71072018c6fb92ff0e42104c4048807051216543e387c123c23cb49148dcb24aa3884b9f85d32c5e4a5c9689078ae7f07b4327882d1c7e41d410a874d22ee5cfa710d2ff032a48728f0c8390c52188484c928f1bde478471093db01ce03846f2521da80e20b4281866d1b961adc9148ef124aa3ab471f90ef1fd608548a5921d0926470a82cc58920b24cbc9fd883b0412082ca478a532c5a28fc746882d209a59949558acd10622a846ce923523a2584caa894312706272c0e4952315122da4919948f14a6272cace8f492e0e20ec41b96d3184a082c327904d17c253dc75c8839186e333c7998f3b25722edc8ab975717463bdc71b93e1261e3b6490b50598b12)) (q (ReplayFast.packedGroup 6 0x4d4cb808fe728c626dcb968b69291e294c51f8e8d105a4134b329571151248e4aa892330b2e16545db95fd280e0a24a9694d31c4a16542cb94ad29ee30dc2098bb70e2e20b441d8be10f824d4cb918ba329e240cc91f920d23524ad490b92c9252e4f84694907c9c4b54847129652adcb52b45db8a53147e3a34416904d2cca55c491c95fd2a424bbc4db94f1224a2e8c7a89652ac4b2734a9192332c4a5b9476c8ba32af653c4ac089b6ac4b2da45298a3f1d1a20b482696652ae248e4aa8952324662a84ace8f470b2a165ca568bb72bfa140c38b8be12c4a1f049a98cfb105a30d461b86270f623cacb3c911f21fa569ca0a4cfb99f626dc8da937b1fea2d549069373249e2e8ca5494d32e4533ee5b48a53147e3a34416904d2cca55c491c9551246657f488a952d29a65c8c5d19033241a485ca2493e126e6441c67d8e90ac4b2da45298a3f1d1a20b482696652ae248e4aa8952324662a84ace8f47295a20c4afe85030fb21c5c5f096252a423bcc61b89b72dda44545aa95972a5a449c99f55158b2a165ca568bb7154220c4a478a53147e3a34416904d2cca55c454492392aa206cc0dc94070a061c5c5b48be11056272ca9192332a2a201c40487c70f824d4c6f485950b2e52b438b9353105653dc61b88391396548c5298a3f2b3a104c5db8aa110623a34416904d2cca55c454492392aa257f4a0387d9107638b40ca81c9298e4afc7978341239a381c61191571d562a84a7896ad0c4246bc5d18b551e5a55a4b7296bb22ae5cf4b474eab974650e48f9923f28923aaa6f4ce191bd220ac209871708e253fc7fa947d2c2937a64db924d2a5a37a4a918b692a5a294c51f8e8d105a4134b3295712472554491995fd225a548c5b4952d0b2a165ca5694f7186e294c51f959d08262a84418882d2e8a5a94a728ba329e246a45aa959719ba544aba2ca3f105a294c74b8bbf27c2441c74893c32e8a2f2c5e6827f0db646eca9f95cf2d6554565b4948f14a628fc746882d209a5994ab88a89247255444e59523246616542cb94ad105653dc61b959d154220c4afe81b30372501c281871705122f84a908ef325de4934b7694f122ee54b46f48b5517464724b52912d1d2e2efca8a93e10392441caaf8e192786342c6aa8fd49d4f52a476c5399a95a1c5c5b48a53147e3a34416904d2cca548477992ef136e5bb4a78912517464e627f3d4ad0e2e20b49bd94ff1fea3f9cae984970c42541c9465701a95a4dccab49701256934a601a933118455c8eb918e97177e4f848838e9127862f2c5e686db2b9e2d546855653a95a53dc61b8839038e2edc41685030e2e20ec5f093391de64bbc25a84b72dda37eca78862122ee594c5aa92fb17463cb48e48d291d4e3a5c5df921527c23f549e19450a8fb125ca8351118fb24fecb128c37154220c4a478a53147e3a34416904d2cca55c454492392aa257f40d981b9280e140c38b8b6917c216542cb94ad2672548477989b72dda44947228b55222251f492790f1225a3b9c94a8fef16d2493c3ec93fb2c4a30dc41c883b0766221c38b8be108264bbca788621174646e4a8a96a51dd252a49908bbf18462ad455b94b32d8644da7f7c9cd1fde449c8cf4ee796d2523c8268a531d1a59944db91252222493cab892392aa248ccafe912d0fb24fecb128c37107220ec4438aa110621c5c5f0882b249a104c94794f10c422e8c8dc97231dd23a5c61193e1279e3b9caaf94732b3141662c49058ac7320dcb1c910d2cdd3da66128837107230dc79991571ed23bda82ccf49159a523cb16882d209a294c51f8e8d2cca55c482c89cd2b3a458caa8970710564a5499793fb10760824105889f0c9e4aac5f088312a4648d4b0981c7258e4bfc0a3832b064e4becb448a892d6237dc92d8feb25fa20dc0f687171012201c9fd87c126a6309441b8717176e28fc4e6959d105a41345508f4716d22b3474696652ae2458caa89233106239a431486210c4e4264a1c8839186e4dec79982f7136e455c8dd957b29d639ec5d18de929ca40cca6996fe9cd320c44158b69105a20ec5668f2d24521adcab492551cd252a4229915f2a5a37a48ae85ef21f237aca21910f09fa430ca6e8d8f04be1ec4b8d5443a8863e6c83a52fd95121c5c404880727f6193c3e093530fb220c441d820925f61c5c5db8df7105a082c91a882b038e5a24a4792ff16d241345298a3f1d1a5994ab889cd2b3a458caa8952324662a847a49707252a227c5f092fd105a20ac41881c72d124bfc32782891e5a48a435b86c124aa573c7348dd525d250042298d7b0f42456c6f986992bca084c8a58e2128753fae95588311076082482c882b265e4fec105961325f6496c03680631bee051cb58962d105a48d40e39689064e0caca4792ff258e2734566952314a628fc746904d2cca4e4cace864f1fd61c5c9fd882d1076082c1048831246a071cb448809100e193c3e0935311b220dc0f68717176e2a2441881c71076082c104923515423d24a47882d209a294c51f8e8d2cca55c48b195512e0e227c327828917c23f5c31486210c4e4264a1c8839186e0be417b937b23763ac48539333042a49dc5be9756a6a7186c9a94fd7984a20dc5db8a8915423cb491486c11fae20e461b8ead1e6641848ab8ec92dea3f6a7f5ca890e2e2edc5b4948f105a41345298a3f1d1a) (ReplayFast.packedGroup 6 0x3a44ab68d60a5ef523c529959d209a2a845448f4716d23a34b32957122c655449198f492e0e104c41d8be11c62422c797835506b20d1c97b8b55249e43c48969619174640cc9529217136e4f84b479112aa1720b441b85030fb220ac39094091076174c9bd950b0b2e5cc48bd831d2c2d35866b093c2ad1f55b483e5619a49e48cc8969619188a311c925830906161e746b591bb2d1d37e6044882b0e42104c0479409011a3edc97d92351bf24e0c7978e2d27ea3f749d3844723e6362275cc82b1076082497d92351d724e0a87dd48f2c5a416404488311056023c046882d1076412487d97532c4e37ec80392ab16d2523cb1690590112272c56695231056104ca04883b068220b451f90fb011a20c404790492ea64c0497b8b55249e41345298e8d2cca55c4ace91632aa248cc7a4970703da542c4db933101362784b82912d25f25b4c5f08839186e2edc1ac83551512444e5508e8f10622da48899126aea720ac41d820925f65d4c75cce2d1d7143ee41d8089105650249fd888721f653da952d37b2c3d4bde39092f6a17b20dc28190bd25494e66398876923994a969529438a0b34164b16882d255620ec9cc88370682567c44392ff0292051c6b9947105523a7ca538d331e660e4c1a0948f26025b4c0f6828902e2596c7d588392d06502c1cf9605269e20ac77e8ef12b1a071c8524f338b1220c26b9c58910764e6441b834120b2523cacf88872602052497f92ab2da607b46128b6914a658b451f8e8d105a4134b328289159a3d245f0883115423674aa897071ae63d24566948f14a658b451f8e8d105a4134b328d9d2aa25c1c550883110764e6441b834120b2567c443930125565b4c5b48be105423ccc97c8bb706b258e40e38a891db24aacb169059273220ec41b83412b3e221c9808831105a1c5cb6992ff05424be420993f523513b664e6959d2a463d1c9198ed91ed23caca1190fc9ed32da49198c25186e3da48ab95e7204d35ce41c8c351ae61fbc3139683105627340e38f2b2b3a548c5448f4724665a5497c8bb72c0a3bf420a840b23ea5ad47ac93b31a8651840668ed92af2586cb514efd8c4e1c5c77e8ff32cba5bc2b4ac7172d2a41246fb94ad1b1d5a0e41c8d4b08263544a1c4ed996d23b64a548ab5156e5a0c78085bd279248048405639a55658b441693992b3e4bfc41d883706824164443930105424be4418882b0e2e104cb6993f52351401e6a59006a35320dc150834103da0a24a1185950b2e4744a5691a92c724bbc92f559fa73220dc82c883b2b3e0ed485d559f8b1220ec9cc88370682416495588312b3e58b49cc92ab20b22b34774559fa6024f8c95f82ab107235ccacf8d4b08263544921559f9056584c9c5959f2de53ba641d8f49291e294c51f8e8d105a4134b328d9d2aa25c1c41b96d315123ba494a883b07664fec51f8e8d105a4134b328d9d2aa22a84418883716d22f842ca859729ee54844e6948b2d7e26dc7a3923319ee54b476c912d23b22e8c74a8e9727c235f488c4ee9905620dc9fd94f6a5df093ca5254f788261c5c41d85950b2e52b4a7b92ef107218848dc8ee8a73316249cc92ab10763dbc1da911110624a9cadb882a9cb3352c2ca8e59248556de0b887170f9616542cb87c526724a3c6fd862125f656dc35b4f6f90764e641da911128463dba9ccc589222220ec4189399038e508c7765127a24e4d329cccb69159a523c529962d147e3a34416904d2cca3674aa889cb2a4648ccace882b08263d24b838aa11062444438b883b17c2508c2ca85971dda52b471694f7186e4e642e985a1136e2adc544924d2a5a3b64896930b110e4bfc8d68bb71fba3f843da95f5242e4f848838e9127862efcb5294e5174653aca7893b523525184b6f530ba91e58b456689cb2a462da45298a3f1d1a20b482696651b3a554491993990ba620c45508a89249a3b642ca8597295a508c415911120b24c2c7b7933925de402c7734fdd9056104c38b8fdd23a651e29ccd1111076508c7768e2d20b258b49559399291e0a242ca859725fe531ca56882b08261c5c4168ee51b22481494b54c790760524443882b295a53dc41c8413105a140c3ec8717298e40847ed92572a0e481403192fb27de37ec97c92ef06821f1cb0b5399a222508c2ca8597295a523c4158acd14a658b451f8e8d105a4134b328d9d2aa24e4c281871720b24c2c7b7933927325bac77996ed16aa2a247735507905a4a5e94b950725d245ecb289040a223162488850078b2a490a888c831222205c441d83b5280e1c5c82c962d2556523c3e585950b2e1f1499c94ad200e20e415a93f3107620b42cb900710720ad42ca94ad0f8a1f2c1da85030e2e104c977862122ee3c1c7968f432cbe3604726928ca7e720ac0e393f31f463b1c70c814925f63a7c6fd81e127ce50e43148d63259e5ccc6e55111a846523cb168a53147e3a34416904d2cca4e4c566905925562edc8888aa11062523c5298a3f1d1a20b482696652ae22a2491c9551280e2da42ca8597295a545494a81c727e63864b1285950b2e52b45db9111154220c4a478a53147e3a34416904d2cca55c454492392aa2501c281871716d2104cb729399100e20243e387c126a63f9cb8089b728c639149198ea6adcb523c20985950b2e52b45449407105a140c38b82892dca201c40487c70f82))) (q (q (ReplayFast.packedGroup 6 0x1f646118c3720720a245f08b5521a646aca04886f1f6e067c0cd81e103ea4b84a858d0f136e44744038809276a20ac4168e492a9e546479e80650ae63bc483c8ead006a33fa9dad5bb2baa55ec4f093b501364d5c97691cd20da54fc3df9740a23b37ec88e864d287146ae5aa883b255620e482c835b24fe20ac38d8205243258a441b962d105a35bc72b85030fb22b348d58807101237f4a478a53147e3a34416904d2cca3674aa889cb2a462d548698f49282220ac55088392c5220dc28187d9184630dc41d820520720a245f0847108fa11fc4db917b239a34048e492e12c5e56ecaea957b2b8e5a5cb2591ec9bfb37f42e9937b0b2e5cc470e4dfd959a523c529962d147e3a34416904d2cca3674aa889cb2a46434c7a4941110764aac41c883120b20d6c93f882b0e36081490c9629106e35bc5508503184630dc81c828917c237f4add95d515124c3a8d5c83920b249fc4158bb72c5258b44168d6f159a30dc81c91ab291e294c51f8e8d105a4134b328d9d2aa2272ca9190d31e9250444158aa1106220dc2818c2317c211c423e847f0b2a4b545d1959b1ea24f3c6a295d515124c3a8d5d11d0c961934a1c52cdabaa56ea804c82d106e140c3ec85d30b2e38f4785849720124b3441b917b235636e4b0f5125a91e294c51f8e8d105a4134b328d9d2aa23d249868089154220c441c9629106e0a244db91251c8a414486993632e1f535cb8795e0a6c720e441d967b01120cf41a3882d2c5220dc2818c23186e40e41448be12c5e56ecaea94a91f263c049c7956704f24d8ab56c8372d5a50e267fccff215d37f64158e492c5e3cf46fe9252ab772edcb608dbd225a56eab17c82d2a9e5464032857320f25004b17527f9076221c9fd88312c5a20b482c88392c5220dc28187d9040a49fc0448fed038e4dbc714910b063e0adc9f7922b2a8e48d403693c51a1a40bc8bf8f169c534fec38b8e290e2e20ec443962d105a416441c835b2c5220dc10296f91e922b34a478a53147e3a3482696651b3a55449b789cd2a465044418927f1512071c94a93fb0a064aac9a289b7222a44d483e8f172dda501cb1f4e298dda192c3269438a0fb2d54aea907ca68b20b42e9848d1e1541f641d8bb710720d6c10292f9067a5a4404483b107664fecb148c23106e30dc81c828917c25b046de912d27c24f3c83e8d45188a311c9a2954f174638a418386cb005e4d249708291239255f4856536f906249fc0e3905910763fb404483b10766221c9fd962d105a20e4b1488370fb20814955828926de442c18f82b727de48ac3e79547246a16542cb806300da06cc6888d0d27d24c64758828926324ce4a569521251e45dc99991c91be248c480f536fa4fe58b482c92ab105a20e4b14883727f620ec443835b040a5be497c833d10620ec41d9936f1ffe20dc9fd882d0a06492441881c7051211f423f963f22f6501c0d981991a023c2c99b91c9006a4b8410f92ed1be2091469790f69fff4474325864d287149fe566962d20b24aac93f882b0e364fec41d910b063e16542cb8fff105611c44db928f08fe523c5298a3f1d1a20b482696651b3a55444e59523107258a441b8d1116aa434c144883b040a4c643ec87cf0fda5d947a494110e362a844188503184630dc5f084130c9646bca7895d30dee54fc5d191c91d1e33dcb5c94a3203e5264b4e95190496311c9df8573218a1d1c6e99076a4ff49fc9fd882b28124474325864d287149fe9fd882b159a4aacb16882d147e41644e5948f2a462edc93f88392c5220dc9fd85031076221c1ad82052df249245aa92f91e92523c5298e8d209a59946ce95512822567455088310fb2308c61b828917c211c423e847f136e45eca1185952456473468092d523922e8c97096b92d764f3c96c810d1c2e485c9f0907d2abe55b49e18e8f19ee49aa96cc3b310720a24920830726ae4b6467a819722d949fe88e864b0c9a50e26a2c83b1b7a54a46a28c45188e492c5df93e1061635ac93f5059a0b2479482c808910563ae472c90fa9d73523c955962d105a416487d8831011a20ec0478fb5076a022441587211d7237e46fd8cd303c2348c9f3862923024b3ca1c5181a0b20224415948f2c5a20b4a0490fb106205c441c83a12556460441b883b076a21bca6a808d011e3ed43ec8eb91bf237ec0f08d2319a64f9c314906525fe066c9d385dd0f6a3d0c2aa907920ea175472a864d2871395641b808910561c842099409279a39549e396fd2c061f0c6e88d7b2c963e9a9d3c82b0e42104c9d39479088e3f942ca8e53267252b492a87c326a5419641b882b0e42104c41d8e3120ca3cbc8dc8e2d259e4e9ca3c84471afe47cc8bd8fc6a30305c4046883b011e3ed41da80892302348c75c8df8a1f741648f29059011220ac20990fb1a961ec46a89438a1f7523cb16882d20b20224046808f10624aac56689cb21f65c1c044882b0e4250249fd86ed0c961934a1c57079d7220aca04883b107230dc9f78bb71bf237ec41688370a06308ca47952315423d248268a53147e3a34b3295712b3a458caa8970708262f8454492f725fe48cc5aa90250f4a190c9248fc9287e1bf4907880920e65aac7685233a91e294cace904d15422a247a38b691d1a5994ab891632aa248cc7a4970717c2493c878912d2c324f3c5d19033254a485c4db93e120fa) (ReplayFast.packedGroup 6 0x4d3c25c9042a4b32734ace8f4724b23d24a478a53147e3a34416904d2cca3674aa889cd2a46504441881c701121cc479c93fb1c32508cb4488070fde3e8428187d9207220ec5f08b5521a64c641a0834b1f5247346119401282a47f4b05877b26e65134a5495d5292e1d9c9465497986a56ea98ccb551062071c41d8fed0112081481c828917c24c64a4b94a92baa395c61a95bb184607b4a5294471ea64f1483f806d2091395e418883b1cae5cd6b9a93eea4ff49fc61a8f49159a523c529962d147e3a34416904d2cca3674aa889cb2a46504441593930e623e843ec9059207220ec5f087ef0b2e51dc99d8b5521a654fc1a0834b184653e4add95a12af554fe566948f14a658b451f8e8d105a4134b328d9d2aa2272ca9193931056165c99d8b5521a61cc43ec927f0fde51dc61a92ab20b23d24a088fa11076081481c828917c24c64a9f957b2b76308c41d882d1056165c99d8595040a0a24a52824b2bdd55ee416933b16aa1c6c3f795230e62140c5508595209a28fc52995d52af61ec46b4862728aa5334af789b72b0a1d1c2e98d80abdf1c6c20987b10c4e52b433f533ba67657ba93fd62d105a41649c9948f105649fc41d820506b658f46b782b71f6e58a439885030fb21fbc38d9423257e0d2c7d4939906424734a7c94310ec21d9c825928ca57f20ec955962d105a4164102939310562b34a478a53147e3a3482696651b3a55444e5952324fe0d6cb1e8d6f056e1cc479c9423176e58a4404943d16aa434c40385970fde3edc6118f492822140c3ec859520720a245f092bf26324bfcb0187a12b8e5b048968dbd279e4f84b8495c119aa335c9a055c1a91e2b3441d962d105a16543ec85030e624aac82c8831105635bc3f785972c5250f45aa8289040a4c6495f92ff06b658f415b8fb72846580c3d095c70e360b8416f95c1291e20ec10292bf25fe2edc38d87ef2c5220c481c882d17c2189476e92291de23abcb3c8ba31c5a54a4af58bbf2c355706a1c928f081a57047168ddb19ea4004b4494fd1be23bc4a248fdb1c023b82ae0c82b2b82362c75a96812e824952b0dd61b2785571e415871b1396548c550882d209a28fc52995c7136e174c7f35603a91e20ec82c8205257e4bfcb14962d105a4aac144960b2c0659fc3b08eed1c5a3cd26b7c83b06b658a439887d9040a523c72b8d6f24324e648e694f90ec21d8c3b38f8b0e3615cc7d3527f8e624fec79c53938b12416441c9629106e20ec1ad8205291e294cb168a3f1d1a20b4826966525562b34418939324fe58f4718910b056e3edc7b28fed038e584c91a8a89064247449639689250206e4418883910763fb49f7806d056e48d40e3967b291e294c51f8e8d105a4134b328d9d2aa22a84b148c23106e30dc102903905123d245f08b5526324c34a4b946321a63f8cadd95d5295239144db80a50146086c119822d01913d9682c88391c62442cb16882d2c5220dc4158f652542554c30294389ecb3d24566948f14a658b451f8e8d105a4134b328d9d2aa2272ca9194112b3a20ac41d905910720d6c102927f154220c4b1488370a06308c61b903925560a245f08b5521a63d942e984712a320d2ca44931925fe3fd438d9731259256ecaea949729522a247a35519ac5a20b47b285d3159a523c5298a3f1d1a4134b328d9d2aa2272ca918b5521a63d24a08959d105620ec82c8839040a38c48858aa12c5220dc2818c23186e4aac1448be12c16340478591c907ee0fc497093732a3242f45448ba31e8e403cb045281a502554a7f1cc451fc60b740179746acff20dc680967f27fd525ea4b94b32682559a7b2cacd291e294cb168a3f1d1a20b482696651b3a55444e5952316aa434c7a49411105620ec82c8839040a49fc7188aa12c5220dc28187d9184630dc81c92ab05122f844db8f6506961e843d19319176e1c6cae396c11b7a56ec89693e1188a311c925956d279e3a443ce830b1ad64f0c8dd8bbf2a862a248014f65936e2b34a478a532c5a28fc746882d209a59946ce95511396548c5aa90d31e925044415883b20b220e41ad820524fe58f471882b71f6e442c55088312c5220dc2818c23186e40e4955828917c2582c680960323924b847b28bb7136e2d544e5882b105a140ca47904d147e294ca038f0b151200d492692ed2baa54fc8dd96c11b7a56ec896900327c2311492593cf1ffa4f027b2cf6525fe0c84b1793192b7654fca6c55c7abaa55ec4f189e12b8e5a5ca9f84dd1e12357c30d97411f4e5a02718d27f159a523c529962d147e3a34416904d2cca3674aa88aa120b220e4b1488370a06308c41d835b186e081481c92ab05123d245f08e571ade4864718929501122a2471e8a89107220b4b149009224a2d5495096ac9c7b2734ace95231e8e504471e91b52b8a5c3ca47952314a628fc746882d209a59946ce9551136e445489a8aa11062140cb1795631cf656ea71ecf49291e294c51f8e8d105a4134b328d9d2aa2504441888392c5220dc2818c23186e20ec102903905122f845aa912521a6174c7fa8e3d244e15dc976908f29ae52a4a8c92cc9c6320ac41c90592c5258b44168e3125425ab2718cf49159a523c529962d147e3a34416904d2cca3674aa889cb2a46504441d92ab107220c482c835b24fe38c4415871b040a4864b1488371ade395cb1e8aa10a06)) (q (ReplayFast.packedGroup 5 0x4a348f98def0ae6359c95a52d58b2e4b527d0cc351f422f845db8f49291e20b48268a53147e3a34b329571139656748b195512a4650448699145279e4544415883b2d72485c9f093a12b1e4424b43903f189248f49e18bbf2a52165cabd4e0f9056383c38d87ef105a57ac79a90432b0a175422086251e164a2ca1c5087905620dc3f7883b040a20b41449087106e1cc43f7882b107608141da9209291a1c6c3ec8171105a16541448df7011a018c720933b1de23b747aa928f1bde47cc79e8f1d1b323f14a158df321ae501ca245087a10e0b040f08d23231a481c97c82272b5e4cec80f508790764bec41b873110760ed4102908721163ed4014938b287a08bc10d56d3a4fe05c4b1e87ef10760ed482c8205255607b4b6982a928e24f8c1ab83610292051c74f926d2d6249fc955883b076a416410282a927c605240a38e9f28e20d040b8963d0fde58b4416828920a6023487692131b0e4cf482c96292c7a1fbc398948d2c5a20b441d927f076a0d0410282a923664f8ca38950f2be1414e0a481471d3e0aa497d905321915ac641580891f46071cb5893152306481c11d8e46ac7b1624955883b24fe416441c927b040a0ed41ad963d2c5258b441688312d6220acb4587cb2ec15a2e41d83b5040a20e4b45835b2c7a49ec7be92fb1f6e39d472090311d3e484c1d08df72c5220dc3ec920906960ad414494ad239a34048e492e126ae4902a56c73b295a4f32920c8392482343c08695c2a4ff162482c927f106e58a461a92ab107608141a081ed29463094566948f14a658b451f8e8d105a4134b328d9d2aa22a84418939320723d245f08a89255a2734b48959d2a46546c7a39411294a56ec9559059106249fc41b8acd2c5a4e4c61295ef255a2f84a478a53147e3a34416904d2cca3674aa889cd2a4620ec102834103da528cb48951b15122a84ace8f471e925044a5292952c525b4c996973706ae0d847c98e7b136e5cac6d1532d8fde1c5c32187b1265a418c9a78627299a542478155bbab7652a489a4f9385123e4c78095612ace4e3c98a970b26c152a6a5495630e2e190c3d88f24a94b58a461a88311076081481c8289159a2d54a5290d32ac25ca4add52ada55641649c9927f106e58a42ca92ad1076081414494a50496104c3d88d692436490aaf7d62910564ab441d820505125294125882b0b2a165caf7527f906220ec93f8a8927261cc4b16882d15424164a47904d147e4aac5668a531e72508c9fd92c724b24e4c3988f3927f620c493f94232c5a20b43f787d920b251dc41881c710763fb4b9a8d6ea8ef51dca47882d038e02243988f3927f638643f787b12c0a) (ReplayFast.packedGroup 4 0x105e58f46ba9270ac7b58f42c88832ac7b1644b1e8589106158f6b1e87ef2c5a20b4955883b24fe53541da9059040a0a24a4781712da620dc3ec8731210e02247f68fa324064a9c0e391d11f6a4bfc0a392fb280e06e474f81e124f6463490396cf21c6526c3bf947b105a1c6c35b9229097245e2a3dd47b20fe585cb6a8fa9262648a491386650e4e087cb319013256d421eb6988370fb249fcb1e87ef2c5a20b42ca92ab1076535482c820510561c6c843834b1f5253e48e496d32c5a20b4b1e88370e6220ec955905924fe20ac843834b2c161f648e6871b02e21fbca47859529aa37dc0468e411de23b747aa86b72a6e4a3c8f98def0ece1d9479e8e0f081a15a46cc926ea39347242c496d32c5a20b4b1e88370e6220ec955905924fe20ac843834b2c161f64a7c95a129aa3ea419e8347184605c42ca83b5040a40e456692fb1efa4e0cb2c8e2d1bea023c96a8d3517463c2ca8f8fa09c5b4aac41d962d20b249fcb1e96d31056421c1a3833d076a05c497d93832cb238b41028f7d105a20dc398834b2c161f64a7c95a129aa308ca47859520722b347da940f287a2d54707853325aa2e8c7d0547b86ae0d8411d823728f547268e4882d1bf60b0469192072b5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008848000000880000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008848000000880000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008848000000880000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 179, 207, 210, 215, 219, 234, 243] 0x8040008848000000880000000000000000000044020000010000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
