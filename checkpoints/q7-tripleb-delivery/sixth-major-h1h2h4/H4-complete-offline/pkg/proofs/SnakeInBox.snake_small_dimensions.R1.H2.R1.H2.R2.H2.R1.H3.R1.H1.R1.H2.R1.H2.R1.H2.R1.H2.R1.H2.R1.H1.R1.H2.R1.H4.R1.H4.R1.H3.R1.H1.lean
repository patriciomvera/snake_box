import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219431845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x107131) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf1ddc256)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x108177) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11b806)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xda1341680d)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150870))) (.fork (.fork (leaf 0x10615d) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0x106605262))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd4da2246)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d432863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1962ac45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e639c728e3)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x72064)) (.fork (leaf 0x13e2744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4e01c)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629451883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e88c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x115195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a473869)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4561234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d89b)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1a432863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820c416829) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x107147) (leaf 0x124898)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b897)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4246)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12781e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xce595242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x101dfc260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3345686d)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x103153) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1151d9)) (.fork (leaf 0xd219c32849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c718c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfedf63ea)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629451883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c336)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x10c15f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220438841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x123816)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c4f89b)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4581300)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219431825) (leaf 0x133836))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbcd722e2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x6604c)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x124818)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb7d68236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe2dbe24e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844e821) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10815d) (leaf 0x102dfe260)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x10218428821) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x105145) (leaf 0xd55a3246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746689d)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1dc33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba372)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfbdf025c)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xca18c22825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619431823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb9d6c236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xf05d9256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x16629451883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842e851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea19431845) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x121892)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3946686d)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb8d6a236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x87)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f8ae)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c32863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1161e9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6d66234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12789e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfc5f13e0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c428831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbbd702de)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x108153) (leaf 0xf15db256)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xd219c32829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f725e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14227c4e89b)) (.fork (leaf 0x16629c51883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f2fc)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2670683088263266c1698130861b12a418a430b934a128c1b5417982f2385a184c1791c290c1e27984f50b4e2024436430592fe263a180c605146a181a17fc79713510bf64d284a306d90be64cf84a304f90bde35b86bb13710bce42989b882f338440bc8e1285d30ba44cd42ef8de21bbc0a842ed84c624d2175c9a110120a544b482970e3a045c0af42e98bfe28fc30042e78dda1bac0a841dd8f4e0772172c75305210b8e07d815e85bf26743498a4f0d210b760a4815e85b7063c24e81f885ab1e4c4a788c4858f20540a842a5934a0a9450b836a8553247c49089b8854b0dbc4d242a38dd226b2150c65513510296052859113410a7e16982ac853b0cbc195814e8537267c0c7849d036d0a5e41c8139107d0a564d089690e2d0a4e4d0818304dd0a4611182ac84ff1e9441c427d83e2267a131c8b5116e054212fc9651359096e44b889b13710966051826484af267c3598a4d0d59094e09d813d02b909464d0826f13fa09aa122c3950726053a121c37506f60572120ce311c81070e0e18c9a847f070c64c423d8386325a11dc1c3192908e60e18c9282ff05fc5d8423782fe2eba11ac17f175908ce0bf8baa846305fc5d44197832e2e8a110c1971741087e0cb8b9e842b065c5ce4201832e2e6a0cdc19b170907f60cd8b8283ef066c5c041f583362dfa0f9c19b16f907be0058b7483d7069458e41e9834a2c6a0f3c1a5163107960d28b1683c7034457d419f833e2baa0f0c19f15d106860d08adc835b068456d4195959a06b40ca8abe83bf06b455d41dd932a0c4a0ebc799135107563c888f70f790746098899a838f32b43d38cae8387323c0008c90836f07b44cf41a993420b4c16b899f0cce1c620d1c99d0d3228bc34b419d95e62bd404ec575013a269a0cdcb7902d62dea0cbcb9717320646334899f032219ac4d04193970e27d45c4418b97662ed40db81c3133a1a044cf417f974a05c45d3411396ca2d8c59b89ed1671036e5a68113169d002e0058b5f169a2d3c0be800b033206945af80db161a2c74597800b034a03445af80db16c22d145a38b3716722cac58d81c7161505f659089eb1645036e5a78b4d1606278c582400b83a2036c0d28b1f03322c440d18b01033e2bc40c5817f0326065c0cd817d001638fc71e8a808017002c547417d82fa2a720cdc19b154d065e0cb8ab48327064c562417f82fe2b520c5c19d15c5036e0d2819901a2067c0d08b33166a2c845918b1d161a2c3c5818b0515fa2bac56e81a9032a062c55e8abf15722ab406d8aaa83532b345638ac9023a06a20e8c1a5033203445a48b4b166e2ce40dc8b2f163a2c3c0e3cafb15e6277457a41b996722cdc59089e7164506b60d68aa902c22aaa0d6c18b155906a62f8899a834b2c4c0b68b14833303440d18afe81a306940d48199032a062c5678ad115922af455f8ab9155a034455541a983422b7a0d2c19f15d9068e0d181a1033a2b820d1c19f15dd068656b800315b1067e572816715cd06760bf819915a505fe0c9817f1585064e0cb81931565065e0cd81971549066e0cd819d1c7a38ec53f419d80162a320cdc17d153506660bf8195158105fe0c9817f1561064e0cb81931545065e0cb81991c7638e453e419980162a2a0cbc17d153106560bf818b155d05fe0c9817f1541064e0c981951c7238dc53d419580162a220c9c17d152d062e0bf8a9f0316064c71a8e3314ed064e0058a84831705f4549417f82fe062c71b8e3514f1062e0058a8682ff2a540bec9951521002e4c88a8280130024516800a82f70024515800a82f30024514800a82eb0024513800a82e70024510800a800f0024507800a800b00144e4800682e300144e3800682db00144e28006800700144e18006800300044e0800282d700044df800282cf00044de800282c300044dd800282bf265c4c989b482bb26544c889b282a3264c4cb89b0829f26444ca89ae829b263400541498f76001a0a2c7b9000d04e63d68006826b1eac003412f8efa000a092c7790005045e3378006822b191400141078c82000a081c63b000503f62d0800681f7167c00340f98b3a001a07bc599000d03d62ca800681e7157400140f18aae000a077c549000d03ae294800281d3149c00140e78a4a000a070c52300050376290800281b7147c00140d18a3a000a064c0070a36001205fc0070a32001205ec0070a2e001205dc0070a26001205cc0070a22001205bc0030a1e000205ac0030a160002059c0030a120002058c0030a0e0002057c0030a0a0002056c0090a02002a055c4ff001102a62718008814f12ac004409f88160022047c409001102262028008810f0c94002408586420012041c31f0009020618d800480fb0c64002407b862e001203cc2ef000101de176800080eb0bac000407385ce0002038c1a3000901be0d0800480db0674002406b83360012034c1990009019e0cb800480a70654002405183260012027c0bf0009013605d8004806f02e40024035816a0012019c0b1000900c60578004805b02b4002402b80fa0012014c07b0009009e03c8004804b01cc002402380e20012010c06f0009007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11ae29d804713310ffe45789a887e737a40d28dea87bb35dc6ba83dd1aea0f8c6bb43dd9102269a1e6c8a513360ffc4d243a184ea0f72033c0671341059e0b380a30741030e4ce86b907e5022e0b380c30146022a1e3c27302de0f1c1e24365879a26b2182c9a103060d92004c00906090b963a382e483ab0cb44d241a9859a06a209bc2b30521009e00281d48043266c0138021026d11a64348a4310e103060b680c088cf1c6c4d044658e3a2682231c7191341118634d899c87570eac4d3445f80021e1a22ec8c713510416082899888b7177c4cc44598bc22662178c00105e1058e0b5816287530ea44d343ad875a269a1d7c3af134d0ece1d989a687630ec44d3445782e219e207fc0ff13310406080899886af0d5c4d1445382c200ba0d3c171034d076e0ed899c80ff000c03f42e188fe26aa134c269134109ae13589a084cf099c4d04007800e0b82136c26d13410da61b489a486bf0d7c4d1435d86ba268a1acc3591345111e46489a8888b232c4d444438d2e2672220c691133910fe34c899c887b1a4c4ce443b919a26a221cc7e513450dc61b889a4886f0d9c4d244358012263a219c935135910c646189a8885f24fc4d6442d927626b2215c937135904b6096899a883718144cd41f78bfe266a0f3c60713350686301899a809326a448a83e906d5011e0248047134614fc4ce40cb83ee032c5b68b6f16ca2d8c08981e701962db40898b6316ca2dbc309899b169e2d4c59e81a11642037c59141e79332050c4cd8b4d16a62cf40d0817d9642170c59140cb8836079c5a78b4d02fa079c5a6842b0836032c0d08b3f164a07940f8819d03c206b420881df156e273c55c442b83ce2d3420d899916722cf406581a082fb2cdc59e817d0341032e59080cb16450ca66a883291aa507660ec899c88530ce419e814e884f267c0de8189036d10964338a6310d90b6e5f486bd17d50b5616a89a8804700ac01182da826704cc4cd402980520572211c9ab143e11fa208c4111595079e0f38b56880b10147034421880a381220dc1e716b106760ce8af683e307c458344199346010c0158358882f1e4c417437d9a020df4681441598721ca461d44139aa221346a9438d913a266a1b6c885066a21a43e0815086b7268c1ab808306b10b5e19f833b10d10b46364821b02be0a86002815c852b31d40cb8c7283df311c6248c39187630b45068c2483d31c5c4d041e386b6268a0dcc9990202279407f41a5894a26920cdc9a306be27341ad4109933204244e68104833326842c68294832f0b4416b89a10eda266a0c9c58d0bfd05fe06d834e82ef0ef442689a6821b0db44d240e382c214aa06dc17705422672068cd01071a340a005c193082605fc0cb819f172a066c0f481e3001603440cc81a516ea2d8c5bb8b210372036c5918b2116ca2d8c5798af501c617244cc40db95f62c3c06d8b2316422d945b18b03160a04342f5899a81b72c745858b1b16622d1406d8b5a83c7078c59581ef02262d020f4c1ef022607a45a28b5d00162dda209c18b177d064e5e98bd108262f040c98bc28827067c5c88221046e07f60c58bbc833f07f420981e716ba067c0f48b4688272dcc0f38b57169a2d3c5b88b6513de2d8a0f3c19f16862d040dc81a1832a2c9a0cfc19503c62cb20cac1e7082610540cf81a10822065220ac19d15f1104e0f88b0888232694209841113362b242a38ac68827267c5648065158d104656380631591103e64080071905103665d80051979102e664833f199510266c1889f1b01101e20389a91bc6245c6f044079346101c4d48de11232378a203c99d1bc212546f144059352380c1f48e0082f738840bd8e2283d738a40048e2a83d3078c59881eb03e2066458641e383d210140ce81e2880b07c4585419d95e606744cc809b15e909f604b8093134e21fc4cc426584ca268202ac99f03fe015413e440398720a3c61d42c7935a0b9c163893483e32c0c0528b0483db2d8c5b2862f0c52057a029c99f03da014c0f84401934622144d185390f7e1f921fcc9ad12a21b6449e43f5935a1ffc1e643f38a6a1a6a1f8c21d136d09be13789a087df0fa44d443ed934a090c0ae805705490fae34a899c87d3254c26189ac87bf18340af43dd934609c4139827702ba0e3c1c889b6879b253c454893e8797120c24689b6878f277c12643c584e605bc12743a784a60574020810a874b132413b824a8723268c241839106bd0e86113808a873f09cc1128165049d0e7606680cf029d0e6e4d2836d06e22754452899a87331fac3f9815e872f269c3c9887b0ffe253c1b7433f93560cfc4d240f59336180c07a85fe86e7090c1ac436f904e269a1b5c8c513510b7642182dd10710d96139826c80cf0994135806706c709d40ae4355813204021a9cdc711f637221a7c24913b20932031c06313490d26318863313710d1e36786d313710d164cf89a50616128c17c836703da01f4029815c858f205c16343418f7e054219ac8150f7e21a2195c5ad102e21a2194c85510a2057a183c885060d0c9e47e890113710c961b589a4860b2284182432397de3012190cc3904f230ea18fc82f134d03c6078810302a10c163b78304863b37c40ba8df285bb03dc16e431b8e8e0b2c1724319826e266a18bc93914b624fa052c0a50b1e266a18acd251a710c4e6c681731b1d)) (q (ReplayFast.packedGroup 6 0xfae1908c468187267406185350d720faa2aec99d08c20fae52483ea8ab700ec080455998720a3461d455793460dec020835c8aab26b437489690865154e5b2861316c5154606d8653049d153e45483e90889153627984f510d9152e0ce83f303160c8c10082db17ad15261bb8379136d15064d5848f035e0b8226ec96509b907fe4cc804507c207fa29fc2cb055914ee1be8cf50a6f335c670453197d21434367899c8a07342c686837d19ae11c211bc74701322662005c3f3046e140c5ea85010a62002a281c1df001514062868bc089ef36641ff8d9a87e72e1c06d8b8883d70fcc4d5419d89ee067423581ea89ef267427b819d0a2a266429e81ea89ef268c0f5804b03390f8e27b850313450f766bb8d7507c60f7428089a287c70f8c4cc4531833e032a262c5bd0a8a1312296c2db178500e60d980388a570f6c1f289b68a5311f41ea84688a4f2d940a18b628a4b16e42de8150807300e422940ef883603bc0fb45238c1e18444dc4521922e26a2178c31105e10f8e290889507c6268a290c893134d0ba64cd858d05d1147e30b8615137114761c1815c8a371ad40af451992d2145e2c6883884232fa41088bea835b30e43958c3a832b0b6c5eb84048227065408981ac8a2b07ac023819c8a27342c288cce119e9143e5f486cd17d500960828025020114365f4820317d513fe27f89a08a1736ac6dd450997d21b245f54465985a0dbe6078c16863f30e43968c3a822f119408b81e881f30c7c07c836e845708a4115814e8a0f0284060450597d21b0c5f54503993a0bfc64f45019aea0f9c6bb44ff8b0a20fc07e846489fb210c07b883882b72d945b1815582aa056c0ae44fb93360b4c09644f99a92357227bcc9d03ae327a278c17702b9139e33d867f02a1139660b8c2c85c7266c2c6883f052e0b8c20d44e38a66054226fc99b0c16160c20d4439934614e448a843889a32684333858d12de07a2181c74709a1075e0eb8303134d13664d1848f008a0d5a135c26913f209aa071c1510996038a269c74309a319f439f41db933a0d6c0fd81da899f1604305860889971a243438150898f1a143418150898b14cc07144c3915622b40a844bf8f16117a1f4c8f711f2057a04ec09d13310d5626083e9085507fe4cc82bb06a907ee0fd81ff02b90fa61f489a8897b00ec0e2845287cf0f9c44889a688ff22c4459815088fb11f444083e3134d11f644389a2846b36746bc823488f735546b344799a5a351a23acd2d1a8111ce6838d1c838f071c678447199ba33c2205ccdd19ed0a5614a840a88df30fc629446d987e3162208cc131851103e6098c2e84030804602416182c22f82206cbc717c1101e0b08bda880b2f1c5ed4239847211fc6ab423983ea11f46a141f583ea11ec69741f583c211e468f41e183c2103c68441e1838e103467941c7838e07840fa82391949071e0e38cde83c30b440f0847518d50b4614e847318a90a761188471188108c6118846f185508c6118846d182908c61008411180d08060c5823117e1062e0b0820117b905860f9818b179100be007800d02c2017414e802e84831b0c10b82d0844325cc3d04195832a08820d6c19516a606b42038b6a83e706540f9824116a90c7618e84048813102420244bb9b86375225ccdc51ba512d66e18dd28967368c6da44b19b4636ca257cd71047912b66a68d628957353c6b044a99a9a3582252cd251a75128667e8d12893333fc68a4495846633a20e1cc5f0385124e63081c2891730dc6254489986a312a243cc37189912166068c1e8017002c5fe423780162fea110cb5303e506561108195165108865928b3e82f738640bd41fd9c323872065c0cb17c9077e0658be28017032c0058be6833f077c5e540cb890a07f411b82210196067c5c9448583be2f3a240c1df179905ee70d817a82f3383c0bc44059bfa1012210cdfb08410c766ef831c8813377418e423f9bb208fa11ecd7f047908ee6be823a862735ec18984091b0d0c4e1898d9288ff34fc23ecd2b08f7346c23ccd05081f33bc206c1c719b508ce6558232843f32a410f4215994e0852205cca303e9071e11c840b081a32840e38cb0881b103465f440b881633320e1cc71038507c663781f083cb31b40f2429598d2078211cc4750472103c633829518ed103e2078c8488eb3144239cc3d08e3309c237cc1108db300c208cbed04632f64100c18b178907ce5b481ac8317101c0c5823104022e2c5b381f28317062c5db440796a209065928b3a833b2ae40ce41eb956e06720bdc24103d605ec71341eb83d638ba120c241080e05ec712440783d638b218ec31d1bde101c6f3431d863a37da11fc23f1bda101c6f2423f863a37d211ec23d0812362a11ec3131b2d08ee11d84091b1108ee1898d94846b08d42048d84846b0c4c6c84233846608d40e38cb8846b103466342338816335210fc21f0466071c65b4233881a331210fc40b19a5085610a821f038e32d210fc40d198508562058cd083eb07d410a81c7196508562068cc083eb102c66741c3838607d414a8c7e83eb103c64641f1847e07c414a8c7c83e3103c64541e5847a079414a8c7a83cb103c64441e18476078414a8c7883c3103c64341df83be08d40658b8f043d077e0c58bba835b06b4119821503ea2e320d6c18b177106760f281f1033a07840d681df0821) (ReplayFast.packedGroup 6 0x78231bca55085d148e4a1852284c30fbc217425d84c209740db44fb9336018427d4635935a260c404843286df311c0f7841506dd18b61f78951048d14865f486d117d512462488521134518ae292859a8a3b340468180d10a3918a619a86ef086110fe519843e8c4f1d043a489b88c4b15e40bf461f800a057a257c9830dbe12ba2e6c0350b99141e049850680cf0284033461d934a090c17e459f9306167a2bcc27704e226da18cc0a10631061e4d08273030e15e230dc9a506e2275408643999a020e6468146198d6a115a30bc9a5094e018421b461586c605fa308c9ad102610ca307c99f0596070414d456198ca0af463140cb8ac2032c3038bde8197032c5fb460797d22fac5eb8a0717a9041e1f7894f075d03ce079810702a10636112841f031918160d2849b11dd16061ea85808b7726b4454853e888b26a422e8a5f088916de2db85bb02a1180e4d2806107f610da300c15d06c6025c016c035006e00b406045ff978610344ce8bf317ea14345ea84048bfb203c13f42f388263562032c84f05e5018e0328063133510e64d1878b087117ee12689df049d170e3ff85c28bf3202444e8866876730e41448c3a8763269c1d889df0765170e4a7853e891713cc4d544878916121c61c8c3b186230945068c228a7f26b42158a59085d12ce27a89aa8963070429f43dd87ba12ca11ec23d0965085611e84b083cb079410a41df83be2fda2b0c0cb17f112ce2b084b2862715846d84233862635546b5421f843e0f8c1198cea8b53087c6734563843e3392189c3130ac508ee6b7823a86cf037c2d4899a8583037c2e1899a857b0af44ce82c10ea626621a2c9a511de23ac49187a706cd00ae0158344866b296c19a45f5935a08bc10d454f8a9e26a227bc4d709ed131633f84c4897b0cdc25e42f186720bc22bdc8150af500e606780388a6b14d44d545f383ae264c3ce45318a622faa206c481081917c643f85a710d917be21685ed89ea26aa099c99b014204ca128c251134117ae4b2842e8bd325a421645e7883a107c0a745e58dbe10aa2f1c94f135917862d985df8eba1ba418142f1883a0bc22eecd6d0475136e26d842e856b017c22942af856a0abc4db45db91ee1e8c4754251859a09422ebc2b30495175606a80d9029d174e3c984388ba30f7425845c1870e0e2c4db448583161214191850d17a9151e2e08413134d01960328547133d173e43f886c8633266c09989d5063100b60168033049517364cc80930211172e6ac826b8ac635a41894213803a00544d08363014209aa098cbe904262faa026c99b00c204c201bc037009e092a01ac035009a092a033c01d002a268416680668a371ae428d45c9803a00541b180c101420e32283c01d003600541b185068b8335441e18d5282b7007400d8b6516c6056c0a389990aa6266a1c5cd010716340a1c3cd031a020e1c4d2438b8716269223dc47b046915ce2b983418f820d022c5c99f0382162a0a1c1430c5226622dac99d0a721d4c21e45af9342308c20a85ab985a310a203c9991672101a2b8c5b50ae1168e4388a4110cd141e129850686c709cc1b14117934203bc08b82e28b27201c40581508393072400683370076164a2d0c03b06ad167e2df859a83df31240f78c23185916761f488ee8b37202444e84248b33088c1d243018602266a2cbc96506c916561e6880908490d8617a83608b27053c1ce8452835b06b418f815e88b32664442853908b1078e4d181e314220d6220cc35b083205722c8c47d10d9163e2b08dae8b17128c0db4335866a21a43e082ee8b1302641cb458794220eba218c5c70b8a054217fc0db0861075e0eb82ff1345027636f86e9013907a63af81e886170184185458188fa21a221dc43b135115fe4788a4d11d515be4cf856f005726944cf805909460c9401582f88afb26a44a788a9087502762be89a08137026c04e41d9933a123c0ec439b873621b221dc45d149210ea0ecc04503b10dce4d1832d06e515f60b28273069d117e3d2845e8af722c425f4579934209b44f082688aef01844cd457582d20aec12345738b6615c644288688adf01841a2456d93460f8426c44bf8f7e12fa053c04106b1023e04780a7136d15ae16c81b68a2b22a44b28940825b0744018812c89ef26b44b288090859086e4b38432842f2fa45f58217043605721efc60b07bd06864cd81a11472079a269c24700da092a0c0c9a305f60d7a09fc13f028226da0b1c1650302058a257c76109a5019603289a485db26b44b382ec880f044c0f98527169908061f98bd51332145459c8407133e0c8c296820087bb0f74257423589ee0f7411a431387ba0c4a240c3f309010a561f18294842b0f8c10a429d87e6067414e8c58843f0f8c10f449587c612520efc3f303bd067e1f9819e82c306741f9816081970fcc06541f5833a0f8c1f981f51a81071e0ce83f307c6071a118c3f3033a08c20f0c19d07e60f8c0f08d1c8acf06741f9840685a30fcc0ce82d08acb06741f9829d18a512161f9819d0401062e1f9819d031507ce1f9819d03e5044e1f9819d02251026005848483d707ac204431d83d60c7211fc1eb047d12ce27b84b2896313dc258423b87ba08ea11ec3dd1ae608f22b1c4f71b3d158627b8da0831b06340b1455f859a04da0dfc5b9102e219a0ddc1bb037e053a29aca0305c1))) (q (q (ReplayFast.packedGroup 6 0x10141918403181e08c40f2836b08d901f64d6894f00f90c0e3b0830280fb11fc215407184a601f4146406980e201a40fc46cf864a01f603e84368d931e9c21b46c7935a259421746c385de10aa360c0a50d491afe18a84a885030dd41bd828081df03bc17146b789de261c2cb89a88d1f0d8c1c28578871b06bc0fd81f8850f143c290815e85030a1c140438380c20e32068c66f0d1e0e0c06884210291109e16c842688c3189c23045d39346223c2e989a28c071e9c30145e98a920f2c1af402d86c600b40ae42d59352245432688b305a90a6e4d686e90bd105661b181590af1017e0de814f00be0a6a104c20902b9096616c82588d6701641924205840a26da332c26b0cca35622cbc9ad0ff2165a13dc9b70af20ae412541c584f615220dec1c503790a1e145828702b91ac609d85010ce51abe6eb823e8d5b06140fc446788c6119c52b89a08693171c2e283488d5726a432888f9088d1aa603181a0805b024c01641a7840a069a352c06300c207da350c7a7021916ae3d3861c8633063c1324195982e16ac32c413b881a19cc0ca85768107266c09d831880f701ec04183688d3f01ec041861a837b06f40a7469d988607c2144c72b0c3e0a22327c5630c9d1a5e0be8696834b06944d543dd8bba0f7234dcd0f09491a660a4841505051a5e206867283b3267415d81d88d2b0c7c2ac81c88d2714740b68398835b163441f417b835a000c210417982f205ea348cd5904751a0e2d48cf8898703ec18044bf8d060e621a4c4c3097e05420d8cb6506922d8a0b4c1b102d11a3e67689a519c60a1467a8cd706fa19ba345c6bf0d8226e2329c1130809193e67c864b9a1e16522e1cd3d08e90b7647c82dc8b5f130404c824a8927335c142407f80ae01fa201cc0f182e103c2d7421997d208645f542858816195467684708507303c118814906d60a52140c28305021522120cc391876100c14241c984822fa2007c011001e072210fc493043d070e0e1821e892b124c24a41fd838612520bcc17903f9129632584a48b43192c69b45958c9634d20efc1df0ca5032e065865283e331740f8457797ea193a062c0c5133903e607c89a68087010c4d144dd8b42268a257c9a5079a22742bb832483d316fc25741d18b8626b20d9c3fb0b290276117809c81e713744d640e9867e1f0a051c0e901e500be0d9802e811b028c0a7408b811a022a0a5c057029607420b3c9a10b1a07a2048c09102cd1596345826a852b159414a403384ca00cc13645f592d617d2346cc4308d91a2e6ac829d9a7a35120f2c29d03c91a2609682428d0f16b42d881508cc30c8c20745ff8bfe193a32acd0d0ca9140e28186608d0b2d940a58b62805f0364017468382e21472237c46f0529071e0f681c68d030c4c6df446f88e611ba33cccd913462694676837d0c850a4616682908b5f16bc1908c428cef05c40ae467598b607c2339cbf30c9d142628481ac8ce30dd40c0424184822faa337cd0b0ca90b262028322800f0b24003466d90f611a22afc0c70abd099e5048266849309244f8824a8cd70c8c60c447386461042235c46b08e519a66718cf48ccb3514331cd0b0cc3195469843839a020e0c681418d831a195232fc421000a06b22d7cc190b5d192600281ec8b5f308c2d78c2d0c91196e6a285ca8cb3315c0f242d185a20a5207cc793129e03e225ecdc711f63722062c6b50ca2110a02dc05b018a12f232bc4d3074d071e0e381e108e619161be8cd68c8711c423945f58ec610d22f8c0a102b9158611682230bea2682289c2cb13410fce13a83f2890b2f54242899e8a0733b44d289a319b20df428944858ace0c8c29680de831b33b44d28ce319ea140a0b4c1690319108661c828918750fce050826e87c7074c5e1430b82da057a184c421061108e62d3889d10dd08d63fa889d0be1037e32180df0909067618580df0c86158411a83e3033a0fcc11c8d668403037c32182008a97190c06f854a88e70c2c239429d81be190c14e44a58616129218ac30b0629058606f816083eb0c2c06f86430ac207d20e3c0df0c86071a118c0df0c8608c22b3c0df0acd0b4606f864305a1159606f86430ac9062e06f818a8227037c08943238c860c8a204c6430811002e321800b181a30820bcc64502f10c2632283088cab0c2c69046538c86302a327c6431811192e1858d22807b197447c863a805f00f401741e18c860c2c06f8ced03c10dae1908c22822b040c08a836a8c93311460784108c8f18b42f2c94f0132269a142c285136d11b623681e4849f26b44a885e480df01bc12746459c1225c4705430b9a2e203468c41ef986607ba146c30b13490a26146828902b9190e5ff822f18010fae4d08c2518620faa1f3c3e71345010e021837b03c5190602183728c47163c6df45a187c21682235c471029311bc14a404b88d6012c4ce414586c6057404b824e826b04d40a2857e827304e40a4857e8c432d945b186230c4226e2203c0df13362d342a9818a83e70d8c137417d81be07cc20340df96422c8c0be80df133518fe2b18cf88507090c14185488c7b13bc4d541f383e6044c2a98b4e898b1f04262463b91da298447744d193421d94268463983ca310c62b429185620a4231bc637086507962b081e4852b158414a41f18ac207c2249c5610925070e2b081c2838f15840e341e18ac2) (ReplayFast.packedGroup 6 0x443a8400f82262d3402e800f13551a6661189a1001612242438415181e306a164c4810196002c0068bc102763074243849503de00441648c18888311044ce429584620a521f3c8850b661c821cac395012104164cc810907ce041214ac69905291dce1d987168543056c34282a103d90bce23c82f28ee31adc4d340839336031c16680828edf163444e88388edb0c840a444c19a5211e426043818a1a267a1b8c9a507020dc232ac813135911c632a8ced08e11da638385210cbd15ae4cf8061094e15aa3b3c99b113a064a220c441088510ee4d4864d08761e2c0a8455b933202641f082b30ab50be603082f88ec702641d2475b92d2121617384328167267405980af122a14cc242472b89ea05e213cc72b04f226822c5c99f00c2162a3abcced134a126425086450ac506366a2818d1a611d561c0837e835706ac14f475380a226a2267c765099d1d464cf8bd505b61d02075c36f0ce9037606e80eb08851d3e4d58a25087d0cae442832a8a270b9c289474d9862311c24a474981a6359207ec0fd082101461f78951129e269c1b1860100a2093237dc6fb0de508065a7899b1332149c100452f933a14bc2ae4499893233b467c440582fa10123a2c18f036d1d0e4d5848f05c115ae4cf818f0ad519de0ad86850cee07b23a0cbdf0ce516be089817d169e16262d38b3884c3026412585af04c113764548402866f268c19b84dc8137026c2c4473f85860b3c4db421d843a1af44ce473d9862311a39dc6850cbd1cde3ad876f13710d2e66c834b19ad064e4cd876503251cc65f48beb0d8a1b2c4dc42ff85fe26a2185c52106151c3e607832105a1029e05383628b9f0f844d3847d0ffe21b21fcc96707f10eae1f785e507551126224870e8ad31ffc2e742ff81b60bfc53984468273260c2fc41358ad20d02013c7a3027204d4013472f876a0bec1d4472d93460f1c24784610ce20572033c06713411ca64d283110c2d06de0db899e8e4f163444e82968a2f227428b41b7894e06da366c03d133d1a9e48f825a8407080c366899c8b2705441a085928d47018c0c886a30b1518ee35386a30c750436121830f02190d761ba835c8e4b2694676851d09411c8e4d686ef08051c864358a6b10d11c7e1ff84028e3b0fa4475471b86ea0dec300464982b6143c32482088e33082c4db404f809e0ea20b3c9a10dd2059a22ec1d713520fa4454845c86bb0bec1ae444194a2110235cc01d003e26941968243061e126c30d456f88aa36da127c9ad1152093a067c99f0a861ae412b403b8ade2692008c0cf0076004213fc58d12de09fa185c50f06160822386c8090e191c5e19480030de507664ce81af03b1098e13184ef1359164e2c9845e84c71cec27785c50b8e098c201471389de1cec2e289ad0b8e098c201435b9346123c022835a8b2305dc1d4411793420b9c4b4811684d302942c6826887a7259441c426787a61642132c26704c912de11784b68e1f113c0db470d92ca17ac52a84328e130acc11582ac8daf0644333858a8b8709ac260c5c31ab512de25b8432848f02641238647098210ba2a5c2c10e760ab2263ca030abd12164ce84c70879118e16c806103f106ee26b81ba8097012c4d140fd82fa121206fc54b01be267207bc0fd01ee118a18fc321063e26822f4c99b0b4e227418045a582a2151407140438da2010a0efc1df17d2032c0cf8bc3178228145f544f7865a17a20ddc4f71359017e02f899e802300440dd40d181a2269222fc8ab08bd08de3a182368607169418145f5924217d218bc31713591b2619f86d6887f10fc4d54289879a1b22113c72d0511022e113808a8de71bcc6a846418c8210aa09dc13b0bfd17ae2f589ac8e0f006400a82088e0b007c00d82088e07011c080457587de25442f28574858f26b44b382c68e030fa40af87a30afd1bfe4d682e705d908ee11d8d591ab6104c69484748dfb22a42f5451792de145a37dc1710651148e4a48522890b121416444f792ca13dc37cca7308651b0e36189ac8def259442143af934e02641d583af09a6021401646f5817e079a379cd530a8e13c2373c2090505079e4cd83df02be160c0f340438562010c30046e58a36110a02ac99f05a60152096c99b07f6018409641cb839a072c08042f185ea0bc2371c48f03c50a6e14d89ac8dc308bc37486df078a2682215c42b0bfd1b764ce87470cfa030a0f9c1f313411b6e4d685559306202414dc29b14e6155223fc47f13591b5e3d384368dab090c1408249812e0922368c22305620f1a358c9191351190633982db0bfd0b265ea899f133a2f0416d82c888bf1e2c22f46279346269434f8375033507d64d2849b062210da0cec1f508f606742c3c4131a5115062ac8208846f0af411b824684ff227413f4515934a061c236c15d04860c3c30d44619346123c00a80170c810dfe1bf8578871b060c1c6443f89460cb42a0442792a2202428a403f93320aec01f81b8869f0aec1b1802d02de0d3a15ac99f0946018421341bb83760ad21d6c9a70b0e0eb2215c481133e2f5c5ef86b086df305c1f58c3306dd0a566128294842f266c5a785270acd08464ce82f70cfa0844313843e8423267433e82f708c106b644e81ac84132fa45f58217133a0b6c4cf82110411086e4d686e90435100e4d689650c690c8e27789ac83cb05f42408bdf0ce6)) (q (ReplayFast.packedGroup 6 0x8341da429f818e0a7a1e0c3c102591bf627789aa84ff201c13f46ad8eb21dac4dc44b988e61bf42c543bb8a4a10921dac3b5077626da0fdc1fb0d5a0572243cd3d090d08fe0f5823e878314043a042058e32000c1024161822614040b043b99b561d3a102cd511aa61bcc1e083b90409121e2448d450ba2121c25a85dd03d6188c11fc1791b9e08fc18442339ab208ca189c31309711d561898dc08b1f163c25c474f8b1e3702256cd4b1abd12266a484ac890f35246af440988121222206c40d090d002e00584868e8b102424341eb9bf207aa18ecdf906390c266fc83088ce7260c4d64485890a26b21bfc745133d09963aa837e81bf09944d0401187f2037a006c00d0021144e3a789a487f304b41fc40b7816e02c4289416182c219ca2d0c8970b4100ce0cb80328eff0c54255422184421f12358c6b105c11dee3bd86fa8c3f1244223405d8016017210bcb39042d07160e282428a1f143c290861e8c6f18dc24c462f96ca18bc5b14279987609e461c477d803e007428e477b817202ec1cc4779817e03241cc4777802a005c28e47759786101230fc61f0411102e66b8493081612623b6cb39080a11cc3b64641933a2f0428786408ee31984386475b88e234c22d4cbdf0b511b7e36f89ac871b0e340ae47539a52192a19dc66f093100ee4d2833b00751d3e34184a48c7b338431e47199aa2354c37d83c107721c62335c66b0cc113de60b84f68e9b056c28e463d887618f2327c37d0c9d06061c7818080671d7c01946e388fa0f5443846d98dc6268a18cc9a105b20c62232c9a118461b64232446f93423094190846e894b192c29d84a48e3f0c840ca470d864218e2179cc0f0bfd09ae179826a84b309644d046fd82b60822038c071181e0dba352c2ab0099109e67084268d33169c2cd44c199c6102a179c2f309810d761ae89a28d2f280c15645f1934217c40f943998732268c1be89a48a3b14744d2468f8c6e1202338c12d0ea22f0a094c129086d196616d86418ca611ca124c275049113765ea84dc8c7b129431bcced19e9189e201814887a707cc05283d288d7100c23546199a4e207c69441398b7e04e20a7c011029d15de0d285348473221411c453d8cea18fa0bec8a91351012e29e804a825b05f433985770c0e101201dc99b07f6266c4d2899f025a00ea242c967090916de4cc8b370b6d17fe3308639082a178619085548bbf267c03082d300a5173e0cf805507d62f045a68b37057606aa2dbc40517820ac40d585af93362d342a985668b5319cc28081128b4b22642d0c87710e5162e239850108050f9e4cf82d30b150e261a083e687070e0c352437f86fe0e241b145958cea1d5a1bfc37f0d1d158e202847288af09e422b4555984611ca2a5c6510c3113de616869c8227044c33985770c0e194a26ec05517be15dc3a88bc30ca513664ce8bc105b61a5a25bc3f90cd60e065e182db07022f02075c40901d5058602a8160894b34442ca44999a221682240cd11094911162d48498887716a467d442b8ac61262213c56319f507c662281f0882b311432c4411986231220efc1df1835002e0ef800a8197032c60d440f81963072206c0cb0015037e06f840e8807037c20843f981be30620bec17d08190fae0be84808227044c20643d789ee268a1d5c75b13590e5621d8444865f16dc2d243039306178217cc2f9133d0b2637e89ac856f13744d642a7929e0eaa11ac671134508061eb85ce83d308bc2a54011865e00420e1c70d1359035e06b839482cf18dc4d6413b87fe12da09bc7bf100e117a075c48701d6070a02ec9a1184a0c8424440558226120201cc9a1184a0c8439e400f8072003c0cf80cb00aa00e402e84ef135501764d68555135101564d08c25026e0c8424a8c471862306c607805d00a901c64d08c23082a1cf202ec4ef135501564d686df1306109c4d44039801e067c0658c4f03fa01c434c813b02262d3426389aa801f2694007832d1355003e5e1800f0902032c005803902ce26945e081e91786269401c89ab0d6e269c5e087130556003c24080cb00161d3c21f898700ba10ac02a85df1342309410086df181e0c8460d84890e9908061ff840283d31d3c4d64167933e1d4460e8487092a0fac1b781ef181e30640b3898303d217841004167935613bc4d64137984a26840058321091101c60058c1d090d01760058c1d090e12541f586e90e3d01560ff8bc08073003c24080cb00162f045e189a5189e07f434c84871836307460787510642122461289ab09de13d421f89ad07fe0fe44d4400f934a003c0898b4d007226ac31e89ad00ba269401c863d135a2f044d5848f0b5e044c5a680c702fa2ce45a782b7178601544c18045134a07a42ef8303181e2684612822f064210242448495188e30c460d81df17aa018425186b700e20f1c3b84071934e0f8404c810b023601c202ac99f05a610fc251858b054e0ffc02a8191113a0c1c4b288090c4e059c3a9831680bb01740ef8bd502262d340638bc105a613cc27a85af02fa2ce45a7889d060e08d42e784d9134e0bd4384408b8116053a02ecc4f03fa031c34c82cd026d00e65e081b51355003e197800f00ba003c24080cb00160cbc164800d189e004401c802f133e2f54031899b17be16fc3208c1d090e12543b383ea80bb07f424080cb001600342438c1d0bfe) (q (ReplayFast.packedGroup 6 0x7ea1f8c5ff0bc1069624d81a4876b17bc4d6439b8b1603f21bfc161096d0cd60b08bd70ace12dc4cf86610a020042188c4af04cd093614086d502de0932182c5d503550c0e150856685e72fa45f5821907e10b964d6894312be10ba16fc3b507510b5e4d082230596063c163c00503e62594148c0a5052d0a1619f83330271099600a868e847f303c4cf8b3707d62f5c1e08c17169a16bc09a41938a8a064a10dc2cb06fd048e052812702461b2441c406780ce14520fac0590c3905860b08548838b179c3a141bb99da144a0cec6950b9505f605280de82c7124c00284b8828f2cdc4cc899b169a154c201413585e6143423d4023804608b411789a9044604744d04133935a0994219411d935a20244b485ed0df20712011c9ab004503e610d89ac81e326b445482c6804726a44d18999110a170c01185b309e626b44048335056d03464d689651152253c3fc8316804726ac66b8c4f166e0fac0be8c0f019604745e0812d06de19d4676863f134a170c4d68809133226a44ce80d513460c0c0fe842b182e008c6db83530bda13cc34c80af0b2e35943b58d29184a0c5461680d1094a34c46eb84871b49036605783aa804726946278cd7166e0fac0be8c0f060607f4065811d178204b41b78675085633b431f899d01e20b6c60b802317aa101417985371332170c4d689a901f204d42798d65101203544d185ed0d3202bc5a781470ed60a1426f8c2508de071c6998dd71a7a0a742ee823d13522cdc4cc85971a521d5425684750d2a067411f4023826a13cc2e189ad101226644d4811d133a03544d1802301b103c609a84f30b8626b44048999135204744ce80d51346267c01180d9934217b4057876a81ab268c48a878b0801008e16981c109e6269424d85c3135a20244cc89a3110a04744ce89a9031e15ac23186bd0bda1a6405781f5067e1efc3b585ed038226942b5899d0936063c23186bd00c20b4c4048999110a245429c80f10bda063c4d2806105a6070424d8809110a0d9c06a80d90a9a06cc2f384af08521b3c011816281e30b9416f855d09ce16b40d9845908b61b3c09980f103760c120fac9a3133a14e421c857106560b94273855c82c7058c2f841358b8626b44cc89a31336227418340f99012268c442899d122a14e44d3813501f207d4326867b10921b92132ca73085907d64d3894f082d04764d285ed1b4a170c4d689a31332221431b8ced0d322d3c4cd88091aca26ac0da817d0562313c66b8b3707d6303c18181fd019626a408e89990b8626b431b89a3101202bc4d481370ed504764d08c2500720c84148867506ce10ac31f886d05ae06cc6eb8641036a268414884ed09d6126c0b4831103ea0e6c08e826504a119066db8353115217ac2cb83ef134e34a412483c7062a147432584871a6219bc67a8ce10c7230b460b854902c2128c030802916c518de27989aa82fb170c4d685ed038605f22c3c5cb0b0e12b22e9c29d0bb9170e27789aa895b11e42e1429d853a12b226fcd3d09110a1666b8ce119ea303c59b828513310e5e4cd889d09bd06960d284a30d990c7e2ac831e826b268c4d38397026a174a2ffcb37169a16bc2c545ef8de22044219449397822cdc4cc86410e9d07ee00d801f03f503466768cd7081a338467a8b4f181e2cdc068849302b6100a249cc0f166e04b460b8c2d19ae268c4d28999092619bc20187790e7504364d2810d02b912fe404896903590a2e04b828b077e0302236c46d134910a64d280d50baa10a4394447b981e2f040968c17133a00440c586390ab2303c2ff8639063f0c7c28743bd8eee1dea0ceccd7134633b44d28c0f08f635446a98547077a215410484bf0ce20672249cced082a1444068440d981e2d3c0898c17185a266c59b840d0c72105400284210d0a100a0d5c2b1035510360898c17166e26646168639082a09e43a7440b8d4220e21a6c34d06490da60408368805312bc36780288733268461283210ac61a32193c2350446010a181c0cb08190bb65b28b6303da18c41934147969e266c6078cd719c233d420586370506051c3378b6516c605c40a18398850b0a1433781470ee20a0a0a3ccd719c233d40a340af816202bc2d8836c816b02d437582ec8603303c59b8549182e308c61685ef1341052e1818c24826704cc0a5815c852b160c1804147892619bc3a682948267266c0a38132838f303c59b89990c8607843bc81710766071a2f7c4150bde158a3b8c1710ef207b239dc4bf017a07b20f0cc0f0c861df43bb851d08420782252c64b094a1df43bb84210c71158e5ea8563133d178659b85e1133107860ad81e08d1f268416682230036007403389fd0be116be59b85af133114de34d868f06fa14da2f7cc0f166e152460b8c23185a2f544cf85ef133117864cd8b4d0aa603f20f8c69d0bc207c22b1c99d17820b6c2b141518a5e05422f7c5ef0ace18e4317873a843722a410d475589f2177411e847508f635142e5823f9b5a1d541a9823e82d30ac411182cd02d2175434b476b930a20241d582e714e6071234ac6850c5e1bea11fc313047d14b62f786950ee214b4008475986a6163a3a7c1ed08051a5638685ee864f18cc193467184f21dca2f7cc23185a268431c86950bfd15261f58670838b26b440489690bdd069e2a481c5034d1cae184872a8e332fa45f581310412) (ReplayFast.packedGroup 6 0x2d341fb828c835b259413040fb89de04fc4d68809067e0704286899d12d2047436d86eb053e266c4d28727113a12fc3b78287061603ec3d3812f06ea0bf429286a8827f08bc111811d134102b64d287bf0f8202e432c89a717d62fa41068131135204fc0d6880d015906b627789ac827f26a43df87c1017219644d381c117d62fa410681310e0e0c8c404813f1352202445483db07ca1efc3e0836d01320acc0b1413f891613bc45481ad03cd02b61b680990566070424584ef09d613b445481ad02c60eac4d082cb0a8602b414f813f07ee167c35241e790120db415989a70756268416583af07de0d5436181e9053e0eda0d6c22d04460eac4d0416389de13b41d589b70b3226820a6c809059102e605c880909de26b205cc4f302c622744cc85a710da19744d4865909de13ac27689ad059222a44a18561133221e4444850d133a2fac5f48347135222a44b2889d0b4e269c0e0852104061c1c4d284a3035a02e40c8814d1332169c324414d93420b2c35182c703cd02e64d488a912ca2664286899d05b614845f58be904061c1c05c806303ce23dc3d185db11e60b5c0a682e88173269425189a9038214344ce82db0c9202e44d082870c1e176a0d6c9a5094626a401181c117d22fac286899d0da60b6c106813105a601841f381910c16049c08d83f70ad626dc4d0828b0d5a06b407b850e82c719746b2836d181e181c0ef8b3707820dbc4d484bd0e0e1c14379850d1782101401189990cb234a44d381c117d22fac4ce82db0016080c098899b169e0b4c15084b903e2087c27784eb09da26b44b288a9134a1d5c251837d00c20f9c0c8860b07ee34f42b582410d7e268461180d901f2058c66c8c4f0d1a0dfc14185dd047a145628a83b91b491976011832d134916ae0b685ab09f919662778597135110b64b4842c853f0acc14f442d85ce10b2324c96f0a1a26744cd889d0e4e02e4143460b934a0b6c36781b70bb60c2a2b5c32d09460704286899d05b601841f3856b0322176c143830b06ea12bc35084fc8337266404c82b3033608d417a855a8a87266c2d7859a81b326b44cc88a9026e202406c44e3913a150c2c68608896f0cec6db83530a15115e4d088090b1a0baa197c4e3065d0e5e1f4851b02be197422b41f583ea057205cc9ab004626640b68397017212dc27e819700c6182a322c9ad0aea0b22320c9a3065a123c1934637898a164a0cac321181e313c2638675169a065428944f793420c846128c0f00aa032c01c84f68b5f0b042df869682a716bc0a94623935a269c3fc894f09de17b4164406f80d601ba0cac493032917be4d18cd906fa003c25045cd8226267c5ea82db0bdd041644281048a83032c1b7873d0a821d0227bc11309ed156e2ad8025045617340ae44b18b461b8c080431f844612c20f8cc0f0d3a0c7c0f84499981e015406584dd06de2f544cf899d17820b6c32984988997065c3ae8696840f026415f84cd049502a61078206811302a4055808882a326a41f4857f0f4a132c4cc899d0e8e05420e1c9ab09de070a0f3c999133622740f34151933a2664380857f0d6a1e940a8460b80a616aa0e1c9ad135222a42f681c28173266405e80b88b1722742c544398cd210e229dcced0a2510e619d86450871116622d853b08b117565ea860b133d137e4c084de82f317b40bc44ff8cd212b4322866285d713fc1754089811226da207c63f0a2234f419d8417081e175230bc99d12221aec22141c5838a26aa1abc49106ad182e4ce8bc10cb117fe17d82de80ff04f4020837b00fd17d61a984868bdf194c28043bb85820ede2cd899a818322741dd4095812a0edc0604153898212b420781528ba725a439341538ba6170a060c1530181179e263899a8bc3152426e8b3904722d3a1b6c36d135117562ee85c39356174420a45af898210e22d4c7ff0cd913d619f886686db1bf44d68951101226ac27a82c886571a1c195836c840f081c0ae450b881e174433185d308290716196849b03891056311858f0a150c0e59b89990c7210541d983028b1726642d389ab10fe1ffc2a645718cc612ac0a445158626142e243831d0e5500264b080088913121c24485150a15155631c87690a0114de2ee852d8c46121a28ac3531b4d002e0ef800a864b1a2419245018cd610563868555082906de4cf80610c2e11540db44ab8efa1ddc210447188e212aa254cd3d0475105e27c829d082612a211dc417053a351411d44df913617d205cc0b90de912e659b8bd70782266419a86490cd5058e5eb8b37178210140b1899e8327064c4cd44b79336182c14a44ad89821d6a1fcc41307f112ae6a985ca895334a433144718b9612b46a885470cf205dc373440f9a7a11c2141c3eb02c2103c0f786750c7a13e414e8d511aa6151c33188550a1e0a0c26044998cd607c21bfcbc119b233b45eb899f08f6144433184ad1a8a19e42e582831aa2151c38c41a7981e0dfc23d40b58036060c0d34029879a00a2058c9ad016202d21e0c3eb07821522249c4dd00aa16a2244cdd10d5d0c766e7831c890f373c357443b99c610ea0f5cdd703d5120634d848888e312042444315862a122222dc69b0951116624084a887f3120425541ef87f207ba21cc471093110a62388d32882f19bc69944018e06266216bc2d7133d0dfe1bf852c826b0dfc09a41fb802e))))) (q (q (q (ReplayFast.packedGroup 6 0xd1e40489ac867b12fc4d6433987a626b2192c69913590c8e23289ac827304e44d6409b813626b217fc2ff13590c2e40489ac85fb11744d642a7854e26b2100c20113590bce2b489ac827704ec4d642ef8a4626b2175c57513590ba637089ac85cf1bdc4d642d585aa26b2171c5e513590b7e32389ac85af18a44d642958b3e26b2148c5fd13590a3e2fc89ac836706cc4d642878afa26b2141c57b1359098e2cd89ac813b02744d6425b8a9e26b20dfc1bf1359090628c89ac833306644d6423185ce26b2116c815135908ae45889ac844f24bc4d6421d925a26b210cc6eb1359083637689ac84131bc44d642038ffe26b20f8c8a91359079e4a489ac839f22cc4d641cd94e626b20e5c8b7135906b637789ac81a303444d441a9833603444d4419b89de26aa0c0c46d02e7005400c83ec82c720244d0896905d5045e4d0899b0eca22742c6827f0a4a064c08b40a180c202940508243095e102a05bc9a307c20aec05b4151898620fa0a6c9a91152266436e86f102a1052e5e08bd5166e08c44cc899f133a0524168814b189d017e4cf82b505b2017a0a0c33f0f4e186a098c99b113a0a52083c9a70ab6066c17d848305bd03ee17789ac81ef17142dc85e6817326744cf82db1782067c3a88bd50b9a14045a78589080902de124872c815b08bc3748186806f00dc3014085935a260c03cc14d1359006e00a801b003a00b203bc9a3065a155a039c1970ebe1c2201bc4a3134900062f68000806b268411181f2800300044d589a909de165a014c7630a5500064d58079000226ac0e18029134a008c19689a9133e0b6c4ce82b1134e2fa44b288a9006e08bc0398035134e000401b822f135222a44b28029133e0b6c4ce89ab036a070c4d28023065a123c1588beb17d21b1436587050e0e01dc16684f3101207a421782e507de2524300871b04b60bec133842506bd01de00089a9115225940e18029134a26ac0118999134e267c16d899d133613cc34c8809113a169c217826707de1902039c9a100e60214014899f05b626740e189a5006e08bc4d08073135222a44b289ab036a008c196848f13320ac45f58be90d8a1b2c382816d0b0a0824121807709e6202406c842f05ca13ac27682350db225241ec81cd04b60bcc2fd8267051e06a40f440858392025c27980d9101213ac276842f07de18b412681cd0db101e627789ac80ef26842c280bf0a0a266c1ef85e880e713bc4d54037935226ac4b2880909de04ca01ac4ef135500060008035135a26a44048064800300d44d68001134e02641b68029133e0b6c4ce82b104322fac5f486c5043a1b2c4d489ab00f20fbc01b89ad07aa0f844d18809013e01ca01bc10700ee00da03cc9ad10120b2203bc107010a0a9a004c921001100d627789aa800326ac27789a717d200a44cf8beb0d96087436282db133a08641588099135626a44068065000226b4454836d0e0a0b2432282e507de2524323839d039a073c279807304b6268c25883e1067e042c01a841880e726b403282b10592191c0e6894911520b9427581b501320db412d8137096210943e08263090a26840b1855f07b6266c34c81ca800326b445489ab09d606d4406836d00020e4c039807900ee15b4164896505ca027c4a486470c22096c0e681cf096210942bb87c103d2058c0cb8173086a26e2032c22d00ca26b204fc0c7077502561ae8362806f00dc1044065845e088c0328132805300a44d5408f928626b2032c969134100ee40489ac80630acc27982cb0b5e219a014c36d0cb2269c05c809905660704286899d05b614845f58be9041a04c4382870709de26b401d83cd113a266c4d282d3018e128c27d804d07ce01840528031028206444b2802906720cf4115870909d613b44db84c90b32092c04789a0807713bc4d68965017213bc15981c100ca0b4c01d81e9135a202409989a8811f089c233403b8a1a267429082db0172025427789ad00ca023c06382d31012070401d8424811f0b4c40481c112ca023c15985bf0bee07a42638456811f13cc212406597d62fa4286899d017213bc4d68809011e025415986d30a62266c04f82c10b7e0c7c4d08969097e174c28c828710a6213c279887111061ab403280f711ca10d204fc80909e6109204ac4ef0e0a02e44d1809f1352023c05c850d133a14845f58be90406025204fc3cd113a266c4d282d3018e0184251832d064902564d68809115225942198095032e0b2c16980b71342266c171827f0a49025615981c103d213cc433408f89de023c32c80b9067e02b44d489a3134e2fac5f4820d02621c1c4d6880901f60ffc4d183e106da026415989a104460e9427584ed08ee26dc04a8181134502561b181ac811f023c25189a4811f196405c833f015a26a44d1836d134e0264159853509de13ac27689ad027e03ec4d083a503ce268c5f58be9041a0f2c4d0880907c20264286899d0e0e0e3c1a1809f0742023c104830b12ca02542e4829083cf02b44d184ed09d62fac5f4820d06da02e41598659134e026419f89a909de04fc07d89a1074a170429a83cb135a20242798d65097a369438387050de634f4694850d178212bc0f389ad0cb2269c05c83e1013214344ce82db17d62fa410681310e0e36dc16b88a90bd60c2c1f785fe83cf33641b689a519da17bc35f85c30bba13e4325863f09ee) (ReplayFast.packedGroup 6 0x9020a1c2a513521b6c0a189ab113a00ec34b8241054a26a40f8825f1356199c4d2810f0c0a22744cc85a70f4e046c08f8192828708bc11184d0824326a44cc82bd0562267428d867f0a5d047e08f8121086d046e15287a5135207c401d85ed0909044609383fd02360a2c1574037913a26642d384cf0a8a00da087c2a5135226642d383bd113a0fa426785450b1a097c1488037854a26a401d81f10bda1212015c5ed021e0a9401b89a90b2e269c0158b4f038607c412f89ab00462cdc4cc83250076169c44e807908660f6413383ef045e044401b802b169e070c6078b3707d6050c15289a900f20fbc2cb89a7004600ec4cc85a7113a099c19289ab184610b44d2414389ca1d4415289a9007601e41f78597134e008c5a789990b4e227413383251356050c15282b1169e2d344d589a903e2097c01d8433045e01e41f783d90b2e269c0e180230db606ac4d284ed09d60484126828c8287268421689a482232f0c096832304920ac412389a4806f0a944d4802b169a2d3c0e18c0f03e2097c4d58b37133226745e0812d09ca309461180010cd610145eb8bd5038200dc01d80090b4e227403c89a508660b94147886d03ce128c030820d10f20bdc120827f0d9212142738121063614ba01bc2a5169a2d3c4d58023066600dc44e83470481043e27989aa821b0a944cc862f13522d945b1814307d207c412f89ab0046167447986b90f4619da015c2a505e6266c0e18c0f135226ac59b802b054a00ec179899b0386303c4d48b37133205845b28b6302b61a14317814307d20434152899902c218bc4d48b6505e6266c5b1814307d218c401d81c3181e07c412f8b37021e0a9412f89a902220584179899b0392269415282d91356266431789a916ca2d8c0a183e90d0a056c0f8825f00460cb42518061071a0dd435086b90afd0726152816116ca0bcc4cd8b630286056c0e489990c5e26a41f481c3181e2f5426e84e50cd63094329866717860eec08e82db054104464d385ed07e9043e4ce84d909ca309433385ed023a01e417287150e16079c2a581ed0f460a5c35388f2821b268461186db09ca137426c8355054a26ac16981b50cce26a40f8825f00460f642b081ab021e04444d2810d068900ae4cf8bd7066a0f045b1815b09ca309461186db05b2000411181c10cd616dc087811107b200aa16dc70b0a950586152803b05e6266c0e18c0f135207c44d58023166e00440b08bc11786139424784f305b63094611866b0ace2f5411181b505620b4c2f6811d00f207441ec80d903d20fbc4d383bb0492269412184a306220c9a179c2a50386303c4d489ab166e26642a98335002205845e08bc309ca0b6c6118223056219ac2b38bd509e60b2c2d785ed0076227413182f30a9a01e44d3847d07de10b44d243038c7209e418144bb865a269225cc42b084e1202253cd3d070d0fe61fc8464891308f424441a793322cdc15081a688db303c4d08c250642021a10bc21713311106627845c8833269467684b6877b183420c41fb93460cb415d8045049a1b62086c4a703f6043211bc99d0882157406d82368257303c256812b0cc50e1e20b83bd09f1081e04c838707161df43bb8206885310a423644898d0212ec24481ea862b1afc18a86f30c7a0ecc31c44b7934633643274499894a0c520f2cbd5178212640f28512895714f4252438587721d642fa81ea854b13bc4d54057870a015c1fb82a488730db460784388737303c1cd81350a2215c41e54397819219441cb430986122672168cc2313422f544cf80710e7a14243a0412b89560b42094c12b025112d64d28243095d05ce1e6889d02e6266a245c63d0efd120669e845a887b040c21e447781320f8408544719b4a177410a84579b6e26a46d2835308ad11b66a2858688b7116c24084130ea5119e2798d6488cb34a469e831488bb2684612871e810f139404344399782267409684050871086e10d899e86d326941bd86b28093026413984d30aa2012213dc6930e2e1992027c9a701320dfc29f826107de013a07ac0f50a35021e346800108e501ee03d83a9010e0da2103c363040e09ea1ccc99d1782067c3a8899f05b62f54202866b0731076e4cd8b4f0a4e07920aac045057606bc196848f03b503fe0aa85d901fd116639789a6800f09c40034457896a115a211c4b50845115e29681ea887313942aa44238a6e07aa18ec36d08e1066e325819b0a15010e111836d008507d64d2832d03e9036606c89a882f305e40cd831c83d705e40cd81ea85c317b421184f505c110d625b89aa838f070c0e3424786da1cb20b3c167048e26b2193c36d064d10b61b68640836f06dc4d2432b865626b220cc76509c5105620a89aa881b18ac4d6430789de0c1c4d64173802e05ca09fca0b027d027e069809f1359102e22c89a487db16a44d64135826a069a180c1c306010f9626b84da847f070c11f43df838610320e5c1cb0e450f6e1b685d687b319744d543d3887226921e5c4ff13490eee1b686d082332d3c08c8b4c876f0db460780cb03be173c5ea43a586de03ac2ca4309978217320d3cbd5133e159c0d34179861205e21d0c1c3181e2cdc1f580ca873b0d4c4d4430983360c220b1c163135902b605689ac871f10b44d6437f92d226b21afc58b1359002600489ac86ab26144d64285850a26b2163c2c71359)) (q (ReplayFast.packedGroup 6 0x1a7410f842b135613cc6b284ed04460e740118299055e313c31c83111b6e1354033405180a2048c0f941258282078c30d8491034622e42bf845108aa032206ec40708da06ec24585d119da1444331829d0bba163c0f584870772172c69e8d44819305f441c40bb817602f44d480530bda26ac279807907de26641738023113a06dc2d38267006e26844d2842d133a0e5c0b081a506fa33b40a182e50012153443c868b0b4606b408d8cd91aca280c6d280591a52088c04b80c90d620374092844f089609a2092cb3709b2070c1d0803900562684190869d0c7e303c3a2821f085606b44d4832b029a110428840dd935613cc4cc889d0b4e06dc2a68879135205842f682e500f2050c02983ef05ce008c1338037134223e44d2842d133a01642d180090d1603244888737052e02ec05e839703860e8401c802b06421a7466c8ced0c7e06941be8171181e1d1410f842b1aca36946948097166e17a430480dd065618ec074c3990a2103764d0822304a209940938180819326a44ce86510192058435580dd024a17cc11080e880770a9401d41ad854a097a027c2a5009d034615280d0829b0a940d6814d1359045e15281171359052e152814b135902b615280ac810b0a9404240d9854a036203cc2a500f10cae1528434864b0a9428a409f854a027a191c2a50c450c6e152838e862f0a941bf4153854a054a188c2a5081d0026152800886170a941aa4307854a105217fc2a506550bf615283ec85e70a9420642e5854a0b92142c2a505090b1e15282c682670a9409940f1854a03c208ec2a5023903e615280f885df0a9419e42eb854a0ce2057c2a5015e26b2174c2a507690b9e152832481630a9405842e3854a121209cc2a502710b7e15283aa81370a9404d42db854a0bfa164c2a505910146152805113590b5e152830a856f0a9415b41cb854a072a16ac2a505f90a9e15282a684030a94100413b854a04ea151c2a50db5093e152824e82cf0a940b3429b854a22a44d64297854a0bba14ac2a505350a4615282ea851f0a94174428b854a0c5a143c2a50dfd0a0e15282e684fb0a942f5407d854a01f2131c2a50d8d097615282d484b70a942cb4247854a0b8a120c2a505bd08fe152863484670a9416b4231854a0a52116c2a50b7508ae152828e844f0a9429f41d1854a07420d9c2a503650876152828684370a941414219854a098a04ec2a501390836152865484130a9412d41bf854a06fa101c2a508fd07c615283f483cf0a941b241cf854a08c207dc2a501f50736152822c83930a9411541b7854a00ea0d5c2a504390686152821883330a941514197854a08320c9c2a50411058e1528202811f0a940474161854a07c20a1c2a503cd04fe15281ce82530a940e64121854a178a08dc2a5086504461528672821f0a940d640ef854a1b7a04bc9ab0976008a02cc2a5135217b42cb4053854a26a44d385ed0b2d00de4d58023006e0cb44d24037854a26a412f80370bda0fd201bc5ed054a269401180ef032e00dc4d486db1356267c0e084a300b2014c08d82430386269c04b8da506f61bcc6278c0f07422cdc5eb83c106de19d467689990aa6044411f868306fa227409f833b0b4e00ec03c826707de0484224853506860ea41e1833c80b30a9444e89a90db6313c6768037022226642a9823f027e369415289a91332169c088889d00c6068408785e30db6313c1d081c3181e2cdc01b8bd707820e94676836f0cea154c11f8d290a2611944cf89a500b2183432f86fb01de008c1be839d0cc60a7410a8129054a26a4388811c8253308c1f88149025212a423c858f03d6121c1dc82331a7a11d209fc999135614441838cd8825326644d583070cf104861528c4f0742070c6078b3717ae0f041d28465004626941be8d290cc60a7410a839d1b6e10543488d3d1a89044615280ef032e269401b899f13521b6c030811b027e0a9462781c3181e0e8459b8bd707820dbc33a8ced00562694011837506f6108431c86831356267c25181c10bbe090c1bb837909e635941d2837d113a26642d3803b135217b427684eb060e15342cb80790502336430c827d134e0fbc288824b1b4a04440db843481df0a944d486db189e070c60783a1166e00dc5eb83c106de19d41d289ab133e070401189a506fa33b444e89990b4e1634015838302360dd41bd84210c7213cc3418d6501de0d7c10d8d29060e369466c8511086903be15289a5006e267c4cc85a70b1a0e0c12f89ab113a03bc20d82d30dae066427986090bda0a3c0738291046103be15289a9007603bc2f6806481df0a9401b899f1332169c4d2858d0706046c4d584a30382227401d825f004603bc27689aa81df03bc15289a9021e178c4d381c3012e0fbc4cc8023134a00dc4cf85a70b1a0e0c08d89ab02420a944d4810f0bc6269c04b83ef1332184c3068023134a00dc4cf85a70b1a0e0c08d837706f226ac25181c1113a00ec15783bf05160eb412e827f0a2e058c11887a7044e10dc08883c903ee039c1474121849613ac14040ef848605c42ef80ee82370a944d289ab006e267c251889d00761a84120410f854a26a401d81f104be17b42174037854a227401d8241021e050c3d187a5023600dc090410f854a26a40f8825f1356199c4d2810f0c0a22744cc85a702c21e9c08d812903250586152889d0076) (q (ReplayFast.packedGroup 6 0x12e0e18c0f074201441b78d650e8a008c0fe8097009633b428889a506fa128433a863f012201641ee4051806e2d3c26e811300a22f0202cc33b07f1012e6768037169e266c01581c3181e0e8459b804b00b2070c60789a907422cdc0288bc1025a0dbc33a85ed04b634a402f85110c7a129a02cc549134a0dbc33a863f012214443868300809726a40258d290bda096a025cd650bba00dc5a7899b03862cdc4cc804b04f20ecc19087170542308c02c80511782062c1cd8d65073a26ac19285cb1a7a351202ccc231aca00dc5a781c3073a2cdc5ea8567073636942c781eb090e0ee42e58d3d1a89012e6b285dd00560e7401186390a22012c6128c23015200dc4cd89a91aca0e744d5802317aa12740c781c10bda13b4275825b064a269c4d286b906fa118c69e86631a8a172c2a38058815302a46b28037169e266c1ce89ab00462cdc4cc8051178217b406c8325134a0df469e86631a8a067418e40a9934a0df43318da50b1e07ac24383b904d6190c2f6899f0cce26944d48001036e00dc5a7899b0386303c0b089ab0046266412d807905ca03644d383ef02861ae4021814b16ca2d8c08686330c620aa2025cd650bba012c5ea8051178200ac31c85111aca00dc5a7899b0386303c1ce89ab00462cdc4cc89a506fa34f43318d45064a09ac2e586430d2a189a025c9a51aca17740258381005618e428881c3181e00dc5a7899b00462cdc4cc837d0cc602a41358643029211cc2b386950b9634f46a240a9873a0c4c0f584870772369204bc037169e266c01581c30c72017c13c83b3178201440d3409180460df419d84a680bf00dc015863906d60f7a021c02313560cb4247804280b302a410240539342063c01b899b134a018401189ab0d7212740db81ad0be2028400a831908a21872028c1b7006e266c4d48161035a26ac01189a5065a018421f830b02761074226844b083e046c02882a3015a084c30e4051806e0c144cd404b873a012c18981eb090e0ee46d2404b805618e42888d65006e2d3c4cd81c3181e26ac0118b3700961c1c38289a50d720df40ae866302b611ac135404b966e10140158639006e2d3c0e18c0f08e605241e5826b038e269201bc9a50096070c60783a10e8a00dc01c802b13420c8434e821f166e2f5c1e080531782101423684451b4a26a42f6825b1a5233b4289846500b2017c02885d10121014602c8ced0096267c4d584a300460df419681c3006e2cdc5eb83c100a62f04202846d135217b412d8d29134e26844cc8663079614440288cd9169a0b9c15a80d700c20fec1e78393048a06f41a684528123016402f81c3074200dc01c802b13420c8434e8b3700962f5c1e080531782101423689a90bda096c6948ced0a260a742ee805900be36941ce858f08ae07ac24383b90096267c01b89a1031e26a42f6825b1a5226644d5826b0122014c02589ab00a20f9c5a640918cf213cc173405f87a2359202cc9a90bda096c0e18c0f07421d1401b803900562684190869d043e2cdc0258bd70782014c5e0840508da11146948ced0a2611944cf89ab0946008c1be832d134e266402c8d6505ce336411185110cc60a7404b8b4d08e2063c178805f01220964228811e812f0e746d289a90bda096c0e18c0f07421d1401b803900562684190869d043e2cdc0258bd70782014c5e0840508da11146948ced0a26119402c8d650ba2008c1be899905ce33642888663053a17742c780510cf209ac1dc848702f1016627989aa80a726ac4d485ed04b6269c01b89a10046266427982e7036e169c44e826700f20fbc21689a480a32f040258bd7038600dc4d08c251332154c59b80010e1d012e4d281c3181e0e843a28037007200ac4d083210d3a087c4cc85ed135613cc1738cd9085626a403c83ef00a6008c44e81b70b4e099c6b284eb09da280c6d280591a5210b44ce804b0cfa313c31c81bb08ca17440e183a1007200ac4d083210d3a336431c84271782008c1be8c0f0e8a087c2158c25073a26a44d58b3719da1444331832b053a126c2ee858f03d6121c1dc826b0cf205242b18147031e118c35c82651a7a02a4102865a809726a40b085ed135613cc0db82e50012266444e85a70a9a21e403c814300a60fbc173802304ce00dc4d0842d133a0df405d81c3181e0e843a2803900560c8434e821f19b210ac6b28da500b234a4111839d00960af43a3874b145e313c4dc86390c2e06ec06d84650bf6174467682730a221c5c331829d0bba163c0f584870772172c69e8d44809726a40b085ed135613cc0db82e50012266444e85a70a9a21e403c814300a60fbc173802304ce00dc4d0842d133a0bdc59b84d917820df405d81c3181e0e843a2803900560c8434e821f19b210ac6b28da500b234a41ce80c30aba0ca402580dd00a617b44d489ab09e601e41f7899905ce008c44e81b70b4e099c01b89a1085a0df40e18c0f07421d1401c802b06421a7410f8cd9085635946d280591a522cdc676863f00a2126c25180e90655014601b89a1059a26642f689ab09e60b9c0298023113a06dc2d38267012e0d744d4816105ca00242a6887900f2050c1f7842d133a0bdc2d18da5035a049401b89a1059a008c1be89ab09e617b444e8999036e168c1738cd9135201e411181ad06f60ddc1bc805119da070c60783a10e8a00e401589a10642) (ReplayFast.packedGroup 6 0x2694251832d041a0db412281ad0592072c09b822304c20904218806d04ea12d42124027934a128c196806104860a3435083490365008e01089ab098e26a415380848043008427989aa804317b40e18c0f074200846278b3700861524075836f0cea00ac2228023134a0df45ea8001005e35944d4825b1a52009c6d28ced0d060cac288866919b2036448a877508dd009e4d4825b1a52070c60783a10042313c59b80430a9203ac1b786750056111401189a506fa00bc6db8d65073a26ac013813719b233b421385110095009e4cc80270b620d9c4d4825b1a5200840db806502c206b408d81c3181e0e846278b3700861524075836f0cea00ac2228023134a0df40178db71aca00dc4cd89ab0d0e028c1718103134230946768321059a144c34b8465056216d42b18cd9029200f2025cda5033500f6321804a804f33b40138cd91352096c69481c3181e0e840108c4f166e010c2a480eb06de19d40158445004626941be89ab005e36dc6b2839d0d0614440cd8da4804f01444d48079028605840db82e500862f544cf80210002313c0178037169e070c60781ad166e266406c8425004e11bc44d803d0acd01464d4825b1a52070c60783a10042313c59b80430a9203ac1b78675005611140178d650a76119467683cb053a11c2025cd29079619a414e826b09521222015c04317aa00840008c4f006e2d3c4cd802b0386303c181404399da00dc5a78b3700862f044d4804b11ee266447c81ed031617b46d28023134a0df412d8d290386303c1d08021189e04b4075805f06de19d42228001005e3594341832b0a2219a466c80d908dd012e02580371336269403089ab094606dc2f683d90042313c0218bc100be000401781c3181e26a40b081ad166e33b402885110cd2336406c842508de0a24202857f17ad01466768023134a0df44d485ed04b634a401081c3181e0e846278b3700862f0409680eb00be0dbc33a8445005e3594341832b1b49012e0108c4f00862f0402f8ced036e26a40b081ad0bda046c4d581c1006e266c16981e9057a012c66c85110386303c1d08b37025a0dbc33a8683134a008c1be825b1a5203ac222802f1aca0cac6d2404b933216b42d8899d135204dc29c89150b26028c21e40438bda269401089ab006e266c0e189a9036e019427584ed056207041698161035a046c0f4807907de096c4d383d90046123c627802f1b6e35940158c0f07421d141ce837d094609342578267084a0c9c230823519b2308c2108da503fa104434e863919da10ac1884021836e26a40b081ad038626ac011899901a20a8c2d98111047e021405489a71342075411789a507de010c2518021085a0eec12484b504cd00860108037134a26a415189a11a7a0344676802306fa070c60783a10e8a02a466c8039092a1284694802b06421a7420c8465133226ac6128161035a08fc0178d65169e0e7459b8bc10dba053405e80bf03da0ca420184f90d1a1774288823d0cca0c92010c037008626944d482a313420aac69e89ab038206b44cd82d909460344676802306fa070c60783a10e8a02a466c8039092a1284694802b06421a7420c846503aa00bc0db8d650bbe0be405080210de613e42384043835a00bc4d48161133e012c2bf87a30f4e2cdc2a48bd50152336467681c307420a8c01c802b13420c8434e863f004626941be8c0f0e8a12542508999135607540688d291b6e359401b8b4f13360e7402981c313520a8c4d080d1134e05840d6808507de00bc4cf804b0afe1e8c00080a919b233b41d0803900560c8434e863f004626941be8c0f0e8a125425089991a5236dc6b28037169e266c1ce8b3706ea010c33b839902960142029c61b034a07b42b3846d0a22066c6d2403d83da06c448f803c80a336940a9404b933e137c59b854917aa02a466c8ced03860e844d482a3007200ac4d083210d3a18fc01189a506fa303c3a28495094202140a1899901a234a40178db71aca00dc5a7839d135623e417685671b4a11b4288819a805f26940258cd9036e00dc4cd89a91356008c196849b005e17b403081c105a6019406c8053134213b42758187030a01a422884d508c6186c03580b4805f012c66c80a9189e025c01785ed01b100be0258cd90152313c0e189a10642303c6128b3700a200dc4cd89ab004606d4017816900260712028c5630292088c01b899b07421d14028836f00561a7410f80231b4a26ac24d837d065a35941ce84450876015c676866880af024402c85dd0ba20c1c0568037133626844d584ed04460b3424d8023065a120c246834b0c3611442b7806704da015c2bc40ad8a6a1134225861b06f6019a054c1b7135205840d6899902220ba411f810f0ae5012e0db80371336070c60789a902c206b44d58023166e26640258c4f01a20a8c08882e9047e043c0428573134e26844d28ced0d720fbc02180a901d2012c62781110152008c4d28da51aca03440e18c0f07421d14028836f092a33b41be84a1135205840d6823f021e0ba44cc81b70ae634a401582a313420c8434e841908ca174431f8037133626ac35c89a7010a0fbc0218001169e0e7433180910bba163c0f58487077209ac321814b0d2a1592054c9ab134a126c01b899b13520a8c4d082cd036e0444032802303aa03444d381c300c207040c7805303f209cc03582990bf5)))) (q (q (ReplayFast.packedGroup 6 0x23d428f802b026100d64d4811100f100b601089a307c205140ae802d01b605b41f782d506ae0822017c021134626944d5832d07c2001c0cc8027133a267c33e87610b7e26a40238041005e033c01a8005036e08d424880c502be22740d6858302a100d601089a901de04441598199134208bc01683ef00f100ce6b28470805f268c01589a0804f26ac01384f3005e0cfc09c402f804e26ac2798231004200bc4d389ab045e03bc0cc89a1134a02dc1f78085135100be088825b1351009e4d584f3021e064c4d48111004e268c1a0802f02c6048443d88710466072410d8837051500be4d480271346043c0c9802f0b8e164a017c021000e2f540cc805d01de303c0ef803913420c846128b4f0926139434e821f004e335c21582bb1352268c04d828f1a522694676863f006a11944cf8161134e064c0878341133626ac2798467045e04440d980330076008401980ef033226846078c25000e2f545a7849309ca0aec4d480271346026c1478d29134a33b466b832103be00e434e863f006a05844d38193021e0d044cd8527135613cc117899f02220a740db81ad09be09f41c482e50b42059c0a18b3903721cc41f1802e807711c416b849b035a09f41c4845f04c20fbc0dc803f008e0d8c071806300f500d6010864b01061472019c111004e268c0c9810f068226ac279847d0e41009e010819901de26844cd82bb045e009c088825b1351009e4d383e1078e009a017c021169e076c288812a805700841f08026800f26ac00389a3005613cc118402b804206dc017802b1342001c4d1836d022226ac4cd89a90136088c12d81ad0396058415b8079026e269c17480fb07de10c41a08581134a128c03081b300f60d8c1a7824b02fe0af4059402f935613cc01989a5133600bc00389a3022226ac3528713036500ce0038231134500be01089ab000e04f44cd89a309e608c2015c2a31351008e09a84a5093214442e883870845001e00389a1054626a2003c9a906da00bc0cc8c0f00462d3402a80cb0072266c1908c25081200f427b821f000e00ac088825a805734a43ab803308c9001e01584130042269401780231336269c01589ab0b7e001c04c84a30de622740c18034805700f40158023169a00bc0cc836d09ee266c69e84f90076044412d403b9a5200ca015c02b0bba359427989aa805708f4021803b005613cc4d5403b8b9600ec6b24043870a369201ec02106da008c4cd802f045e04444d58bc109e61adc4d381b7050a08c44d280b705360fbc1314033806613cc4d5403384621062015c0330046266c4d586b7134e34a422b8d3d027208c46a289a519da33641be86630a220b2c01089ab005e008c5a6899b0b7e001c1b68099093a063c44e89a5006a0a140db83e1033230941178321181e0b1c01e801d061e00ac1ae861d1782011c0318113010e194c39987350e722f5c07a855c807b08bc0cc81f305d6029409780fb01ce1cd40fb403388ae00840c789ab093a0db40ec899d02de06bc15d8045091e008c4cd85bf005e08bc08881b7113a0a14118886d04020b844d2815506b60ffc13a8093003603fc1f783e5006609a420d403580420664117836d003e0acc0e082cb0e6a00d403786c103f100ee27989aa800f00ec1658006807726ac00c8017002a000c0c8818f134a07d419684a30f4e12d40db81ad09fa26a40b0871c800f008401e80071356010400c8017002a008c4cd85bf005e06641178111134a07d419684a30d6e0dec3d38369096a269c0db81ad1072080401d80a501be09bc05582770086138418681dd00ea0bd41b083b109060222021c2a501e500f600c8017002a00bc0cc89ab134a07d419687a708a205cc0db81ad0191001e01082b90416055c003403b80420f84246835909d21092011c0210076269c1f080228077044412d89a8805f0adc4d4402b804204444d584f310ce109419f835a804f17b44d4825b036e00844d489ab098e009c11782b6804f00844d584c70bda26a412789a701322694013802b04860cb416483ef075200dc1ed84590102186c24f849709d615e2015c0211356131c4d481610bda09d415b822f01de00ac4d485ed04b500ae4d3803b035a0acc1304027935200844d584c70bda06dc1b6825b0592269c1f7824705f600da011c023004226944d584c713520cb4251869f00b6075c2f681b701f2096c16482b7134e0fbc17a8223007a009c01082d9002a141c2f883a30312022a013c02b057e008426389a9044617b40db82c9048e0fbc12d89a7039606b40b089a509460cb4030836d0482098400d84d306c6009c25a871b000601042d583e903c6124416d402b8042131c4d48223036e0b241f7825b134e072c0d68161134a128c196806106da05741218027096a000c03f804106d2083c2d583e903c60fdc1fe86250c3d008e4d589a900460acc010402380422694011802b00ee058426386b7134e0264106806106da17b40d682c9044609841f78363005e0ea201ec02105b209cc149809d011900de01082b30556088c00d8656805f2694196801f003a020430e402b8042058426389a50d6e269c251832d041a01841b685ed00560af415d81ad0592072c09b823f04460fbc21880fb036602cc36783690c2900ae01084c7041a17b407c809900b60b641b6802b02d60624112839f07e6009a015c02102c2) (ReplayFast.packedGroup 6 0x562015c0210082005c00a87d709220dca00dc0050042001c4d584c7133622744d2833f06da088c1598db7035a26a40f381610592269c1f782470482098400d84d301b6090c0098003003a009c223800d8fae1244006402780420cfc0eb87d30aad00760d688db05b9004e0108005134a001c159836d044609c44d38763006a26a40b084c7133622741b182fb08b20ea40bb828311b6004c3e987d7088d004e27683d6801b001401083e1046a029a002c9ab000a05844d44005804217b40db89a900ca00dc4d2803d134600ac002899b05660db44d0822703a20fbc12389a709a60f8401f802109da26941b6803d134613ac2f681b71352019415989a1044e0fbc123824b050207444d383e109a60cb4015800d0946070401d8007000a266c00980cd005e01cc16281070086008401e84ed06da269427585ed036e26a403289a1044e0fbc01381d1134e001c6b28da519da17bc6278d2919b200145a681fb1782044c00e84650ba2308c60784e50a8e156431c802c808712d42a685d90b1a106a01fc14f05ea01dc02783a909e20bba01bc9a902c200841b683230132369401e89a3134206dc2f68317045226940158ced0bde33640138007189e35946078005169a266c1598c23044e07440b383ef052234a40b28bc10226139400e8465006e17443b787270f4e05ec0fa86390a8e00b201ec027000a266c01d85ed043100ee2f68005133616f42dc81b7134209fc14340378042269c1f080051336268417d859105dd00d627589aa805700144d0802b0342267c0db8116805700144cf84d11335009e27989aa803b33b44d2836d181e00145a680550196308c2728071095500164d4800507de06dc4d085ed045900164d48005024200aa002c02106da00140db82b3134e026426989a90bda0192002c0050bda06dc4d0831703ce26a2002c021018e0acc4d38099004e00141298105004e268400e87c10f7e073c08e89a8803b008401380350bda26940028253018e06dc43883cd08d20134676803719ae26a401d801d0a2100ee0108027006a17b44d2800504a6031c0db8871079a11a4026899f134226ac15989a900ca132c18b81331b4a308c1b68c0f169e13742728d2919da001c627803719ae2f5402a85410cea18fc25280cb074a34f424c889711361c846b284a70bba08f4058813702c200ac078838501460b940a180e104f61a2c12b403589e626aa00ecbd5134206dc18b813303420a54627836d181e00042f084690a022d3c32982171786035417f400b934a125c1b8400580321bcc69e8d29006e335c3be803b135600fc0da899d178207045ea8007189e00141b68c0f03be067c1688675007a13e400e800b03fa1c9435f8d650bba08f4611875109ca00d467685110cc635142e589a91b4a0e1201fc021004e00dc00c86f30bda00ec0038c4f1aca34f43be8cd706da34a40638527036e303c4d08317184626a46d2806502660edc14f81a1032e1d145ea834103fa178427280710cea10ac18a85d119da18fc32584f90bba117c17982ff169e2ce410b83850736196a01ec64b19da18fa01dc4f3135500de2f68021135226ac01d86b919da0db4607803f008a2f040cf80cb133a009c0208037000e313c6b28d29018e149c0db82b30002268418b8065026602c434b819705a60d0469e875108be1bcc01e80c1074a2ce45a786bf03ca13e4238403b804226a401f802706a200dc4d383e106da026406381b70566268418b8253074e04242f68065026600ec027403f935200840138037134e0f8404c82b3037217b401ec1b713420c5c09980af0342065c2c9403b815e07240e7403789e626aa013c9ab09e6009a017c021036e0acc15685ed00c900ae2598078804f00846b28c2306da303c01384e5005600bc4d389a307c20acc04c80c7074e006466c800f000e313c0ef84110cea10ac4d58d291a7a1bcc18a84190d7213e42384035933e001c627836d181e308c4d083090c7210e405c8b4f0cbe0ef459c402f8042268c66c800f000e313c611836d181e009c272802b03be104433a842b1a52151c2ac8639091618f44d48d651b4a17442a38d29005b359469e84f90a06007a015c021000e26ac0db8bd5038217b414f80651351009e0108007135606dc0138bd5038217b414f80651351009e01089a3134e031c15980010e82009c01089a713460bec1f0809913560acc00087410926067c5e081b5008a123c1ad810b066e0cc408c8708804f067c1298bc1008a11da00fc5dd1a8a007a003c007056e26a200fc5cb0709001e01081b7000e268c077802d133606644d089a90222058413e825b07de091c4d3802b07c2007c01b400783520444087802f0862001c4cf8027133a03ec0c983410a6626a40b089150cfa08bc4d381b70b4209f417284df07de050c17b8236805f04dc4d4402d8042001c4cf8027133a043c0c9822f135204442df82b3005a0d0419784c5122a07340e4878b04361694004802f134e00d40d588d7072900d60b3828b01b60b6c047814311ea0842017c9a9022207c446b821c805b26a401689a702420212016c02101de00b404c82b3045e134c1f78085135100b601089a51356268c19683e1005e0d740778007133e009c4ce867d05661d842df8199134208bc4d48009019e00b400a807706e6075c2488035011e050c12082db07d2)) (q (ReplayFast.packedGroup 5 0x34f419080011352369404d8013134626ac66b84f30015004e4d3801108b6004c0a48015048204a416f8c2508de175432984f317860b9c0e98100802b0b244d440138042027c00983ef0591004e00280211a5226ac11182b30d2e269c0088643189e0db460783b7098e2d3418f8bd509260dbc33a863f0c960f6c12a845d0a2212b420b84a91a8a08541c2858709e63592008c021000a0acc1b682230ec60b3c1618207099a1702006c021000a33b40018cd7000e313c1b68c0f0446268c04f83b71356131c5a682b3063e2f5424983a50f7e1f0469e89a91b4a096c0028021000e313c1b68c0f0446027c1db89ab098e2d34159831f17aa124c1b786750c7e266c34b82cf0586267c19089a71a5200a41ea81750716359417380c108b6192c2e88b39027e0b9416f8c2508ba144420b86630bba35141c285870592002432181430292188407e400b804200146768007189e0db46078223013e0edc4d584c7169a0acc18f8bd509260dbc33a863f082634f41d287c10f7e26a4090831b08ba102c2888c250f26026c6d2899b0002359410c82e70182174407b8b3904ba01f44ce8bc3022a0f143b687cb07a60784681842904760e12001c02100060f844d3825b1351000e01080030132269c12d89a880070014010800b1352000c4d5822305660db40d6816104b60b244d383ef0482098406d80128017001401080030036001c1b68c0f1356131c5a6805501960cfc11182b3189e00343e087bf013e0c7c34b8bd509ba0e941b789a90042001400381ad135634f4676836d04460acc0b0825b05920b7c4d38d29006a0fbc612876304c2065426983af06c6119437982fb08b213e41d4873f0102002c1e48032801b008400281ad135633b44d2836d04460acc66c85ef135236940b0825b06a60b2400889a71a5200d41f780450ec609841b182fb08b20e440064011804200140d6836d04460acc0b0825b134e0254130400d801a00140108bc106da303c4d584c7169a01540658d3d19da26941908c4f01a6359407280ed16c62ce4008818b08f607bc34e86830045003639f869680070014010800706da303c4d584c7169a01540658d3d19da269411182b3189e005400b80190082009c015802d000a00844d28007004e26ac263899b113a000c1bd8005004226a419f836d04460acc0d6816104b60b2400e89a704820b6c0068260805b06b401680210132269c12d89a8805b00b40028021000e131c4cd82b3013e040427982e6805b17bc2308373133a2f04241848d1352044c0b0825b06de1aac4d38d290cea1c5c13084b70d7e00b427c874908e100b6010800504460acc0858697059e) (q (ReplayFast.packedGroup 4 0x86411c82fd08d211740df84b1004a34a44418877097218f44d4800f004200140db80070016268c04f89ab0006131c4cd8529135216f410182b3013210040028021122a06dc1728223056606b400481370c6e059c17b84e70c9a074c221400f933a2f0c1dd876d1b4a1bcc25685d109f2007a005c021000a06dc69e800706da0c84607800d184a102404c800304460acc0008c4f07c20df4007809f076e00e433a821f002635944d584c7063e266c5ea85e1113a086411c82fd08d211740df85bd004a07fc69487df088a26745e0876d0876120432589a90042001411182b306da080c02486f309f2177411e800b031a172a009c4f31355003e1be89ab09e600840028cd9001e001c627800d06da303c4d584c7169a015406580390cea088c0db899b0006227401884dd08ba12e42138bd51b4a26a469e8c250002359411585a30ba20b040ff8bc10eda130419d84a70bba0e1433c8428801b00840028003000e26ac263899b001a0b04069822a801b06dc0108005000e0db411182b3135226ac34b8255063e267c263899b062e0984099813f039214940e785450ecd000e0db800280170e146d2400380060034010800519da335c0038c4f06da303c11189a3013e0edc4d584c7169a0acc18f8bd509260dbc33a863f074a266c34b87bf0f82) (ReplayFast.packedGroup 2 0x5ed0002269c12d89a8800300840028003000e0acc000899f1356131c18f84f313360b041154001934a000427989aa800300840028d65000e313c006836d0446002c4d1809f076e00e433a8321181e30942048cd703fa06dc69e809900060acc00089ab098e1a5c18f899b00222f542f08529113a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000000000000000008000010004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000000000000000008000010004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000000000000000008000010004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 100, 123, 206, 215, 219, 231, 234] 0x48008804000000000000000000008000010004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
