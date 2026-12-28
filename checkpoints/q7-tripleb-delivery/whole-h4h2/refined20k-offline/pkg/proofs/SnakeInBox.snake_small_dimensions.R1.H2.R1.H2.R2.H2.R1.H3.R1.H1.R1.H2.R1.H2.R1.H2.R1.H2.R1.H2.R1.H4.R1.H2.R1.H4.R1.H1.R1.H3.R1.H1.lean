import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xfb5ef3dc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x184f022aa)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x134e6227c)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43284d) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x111e1c268)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1546a128e)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x106605262)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a616c2b853) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x142e7e284)) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x122e3e272)) (leaf 0x1c634c61883)) (.fork (leaf 0xea19431825) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1696cb29a)) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644b889) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 60 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 37 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 46 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 24 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 32 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x130830)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2bd)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13b66f280)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x13783e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15eeb6294)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ce12266)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae17c2b817) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x149e8c516)) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12c651278)) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x176ee62a2)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 39 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 49 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 43 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 35 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xfe5f525e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x18bf102ae)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x137e684ce)) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11562326a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x15a6ad292)) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x109e0c416)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x146685508)) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13b846)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x16fed829e)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 22 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(prev h 38 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 28 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 25 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 54 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1035ff3fc)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13ee76282)) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11e635270)) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0x1de3ac738e3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14c868)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x134838)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1468dc)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x130e5a27a)) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b43582d) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x17def42a6)) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1662ac51883) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 36 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 58 6 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xfcdf225c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1887092ac)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x136e6627e)) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3582f) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11462126a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1576a7290)) (leaf 0x1d239c728c9)) (.fork (leaf 0x10f18d) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x108e0a264)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe616c29813) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x145683286)) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39857) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x125643274)) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x16c6d129c)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 21 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 38 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 28 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 47 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 25 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 53 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1025fd3f8)) (leaf 0x1762b45588b)) (.fork (leaf 0xae15429843) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x141852)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x11be3026e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e859) (leaf 0x1de3ac678cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x161ebc296)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16626c49883) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10de14266)) (leaf 0x1622b454831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14ce92522)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13d84a)) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43582b) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a6ed2a4)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 30 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 26 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 44 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xff5f73ec)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2b5)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1408d0)) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11762726c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14a8e4)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11018f) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x10ae0e41a)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x148e8a512)) (leaf 0x1d639c71863)) (.fork (leaf 0x104a07) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x129e4c276)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1736df2a0)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 22 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(start h 2 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 29 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 43 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 34 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 55 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1318b2)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xe615429813) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14167b284)) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x139842)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x165ec4298)) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae27c4b893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x110e1a268)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c2b853))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x14785e)) (leaf 0x1ee39c53867)) (.fork (leaf 0x15226444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x133e6027c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1816fb2a8)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 51 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 37 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 59 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xfbdf03de)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15687c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13f84e)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1358ba)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1488e0)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15626c45883) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x107607262)) (leaf 0x1622bc5588f)) (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1438d6)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13a844)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x14e86c)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 21 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 24 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x101dfc260)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x63e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13be70280)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11ae2e26e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14b866)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625449883) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10d613266)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x14c69128a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12d653278)) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x152874)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(finish h)⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 30 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 35 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xfedf63ea)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x18ff1862e)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1386694d0)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13683c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15b6af292)) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4780f) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10a60d418)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1448d8)) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x128e4a276)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x150870)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 22 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 63 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x103e003fe)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a616c2a853) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x142854)) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11f637270)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc758e3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1656c3298)) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x110619268)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15069928c)) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x13e8cc)) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x154878)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 23 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 31 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 51 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 45 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12f82e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x15787e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1376674cc)) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x114e2226a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x149862)) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x10960b414)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x145e84506)) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33857) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x126645274)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14f86e)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 38 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 28 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 25 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 42 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 33 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x102dfe3fa)) (leaf 0x1d62b45588b)) (.fork (leaf 0xae15429813) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13de74282)) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x138840)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1626bd296)) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10e615266)) (leaf 0x1101b1)) (.fork (leaf 0xb215c2a849) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14d693524)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12fe5827a)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x153876)) (leaf 0x112a23)) (.fork (leaf 0x14227c48821) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 50 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 36 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xffdf83ee)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2b9)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13ae6e280)) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11862926c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x15e6b5294)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224447889) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1338b6)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1722d41c835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14968b514)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f42e83d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13c848)) (leaf 0x1111c7)) (.fork (leaf 0x1d21c434865) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x151872)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 22 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(start h 4 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 39 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 29 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 49 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 43 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x105e04262)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xe616c2b853) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14267d284)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x121e3c272)) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x14d86a)) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x11161b268)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x15369f28e)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13466127c)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x15587a)) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 24 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 46 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 37 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xfbdf025c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1857032aa)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x134e624c2)) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x111e1c436)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x148860)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623445883) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x106e06262)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x142e7e4fa)) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1942a835) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12363f272)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d436865) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1696cb594)) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644b889) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 37 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 32 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 52 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1308b0)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2bf)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13b66f4dc)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1378be)) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x15eeb656a)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ce12422)) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1458da)) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12ce52278)) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432829) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x1776e72a2)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(start h 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 39 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 49 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xfedf625e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x18c7112ae)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13866927e)) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x115623444)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x15aeae292)) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4780f) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10a60d264)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x144858)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13b8c6)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1706d929e)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 22 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 28 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 25 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 54 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x103e00260)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615429813) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13f677282)) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11ee36270)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14c8e8)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1348b8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14fe9828c)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x13165b27a)) (leaf 0x1121cb)) (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17e6f52a6)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 45 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 58 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xfcdf23e2)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x188f0a2ac)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x13766727e)) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x114621440)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x157ea8290)) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10960b264)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x145e84286)) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x125e44274)) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x16ced229c)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 21 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 38 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 28 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 47 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 25 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 33 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 53 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x102dfe260)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe615c2a853) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1418d2)) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x11c63126e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x161ebc576)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10de14426)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14d69328a)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13d8ca)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17aeee2a4)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4c821) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 26 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 44 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xffdf825e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2b7)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a66d280)) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x117e2826c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac578ab))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15deb4294)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x133836)) (leaf 0x1622bc56831)) (.fork (leaf 0xbe1642b817) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14968b288)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12a64d276)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21c434867) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x173ee02a0)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 22 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(start h 3 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 39 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 29 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 49 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 43 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 34 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 55 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x105603262)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb615c29843) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x141e7c284)) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1398c2)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x165ec4586)) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x110e1a432)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1478de)) (leaf 0x1ce31c53867)) (.fork (leaf 0x19226444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x133e604be)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xa213425845) (leaf 0x181efc2a8)) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 24 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 51 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 27 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 37 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 59 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfc5f13e0)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1568fc)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13f8ce)) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3584f) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x113e2026a)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x156ea6290)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1328b4)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x144e82286)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13a8c4)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14e8ec)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 28 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 47 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1025fd260)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13be704de)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11b62f26e)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842f821) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1616bb296)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16625c49883) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d613424)) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14ce9228a)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x12de54278)) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1528f4)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 30 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 50 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 44 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xff5f725e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2b3)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x140850)) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1368bc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x14a864)) (leaf 0x1da3ac658ab)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10ae0e264)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x148e8a288)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43a859) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12964b276)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32829) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1508f0)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4d897) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 22 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(start h 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x131832)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615429843) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1428d4)) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11fe38270)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1656c3584)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x110619430)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x150e9a28c)) (leaf 0x1ee39c63867)) (.fork (leaf 0x19224444809) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x13365f27c)) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1548f8)) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 51 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 45 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 37 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x12f8ae)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1578fe)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x137e6827e)) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x114e22442)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1498e2)) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x109e0c264)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x146685286)) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x126e46274)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x14f8ee)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 38 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 28 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 25 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1035ff260)) (leaf 0x1762bc558a3)) (.fork (leaf 0xb615429843) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13e675282)) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439835) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1388c0)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1626bd578)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e615428)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xba16c2684b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14685c)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x13065927a)) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b435865) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1538f6)) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14e29451883) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 50 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 36 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1005f93f0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2bb)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13ae6e4da)) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x118e2a26c)) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15e6b5568)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x10c611266)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xee17c2b817) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x149e8c288)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13c8c8)) (leaf 0x1a232463889)) (.fork (leaf 0x1d21e434865) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1518f2)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(start h 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 39 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 29 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 49 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 43 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x105e04406)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb615c29813) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14267d4f8)) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432855) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12263d272)) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x168eca29a)) (leaf 0x1f63cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11161b434)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x153ea028e)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1346614c0)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x1558fa)) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 24 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 46 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 37 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x183c11e827697a719dc1924bd1892618225dccbb913f52f3e5dc89f897832f043064bcd8a7e0a8c3054bcb8bc2177c30f4bc9885617d42d04bb1976218225e3c3fd15bd2f1613c860e978704b41914bc184a2199c1294bbf8b3e1ad42ce4bbd93620b644d94bbb93ca0d144f34bb993ea2bdc4fb4bb7882215f25dac4b917612ece242848315b52ec62f2841109192eb628f8bac975f19e413c4bad8a3a2b6a5d5c4490d2e112a5d4c2770c1d2e9e13d860e974b089c13f4ba38c162e843358210974308543054b9f88fe184a5cec0c3080618425cdc1eb03ca2b625ccc057076218325cbc195026606125cac607081a11225c9cae507ee109c1f94b91825206225c7c26f04da2b725c6c1130c0d2e2e3018053032a026a5c4c55b0aba2b6a5c3c60b09de16cc27c4b8585560ca25c1c60f051a09e45c0c24704922b625bfc40d0aba0fca5bec60708a61a4c2264b7b8cba12225bcc34f063d2dde289851715b52dd618f8b73848a090c56c4b7189fe182a5b6c60316da0a4c56c81c104052dbe119822f15b12db6301829316d7012c04b4b2d8c1e07bc5964b69847208dc56c4b678432086c56e4b65942a2892590cb2111852d8e59088c096c32c8445f4b5f964222f258fcb1f0fd12d7658f87e696b72c7c3f24b59963e1f8a5abcb1f0fc12c3658687da96ab2c343ec4b53961a1f5a5a8cb0d0fa92d3e58687d295ff2bfc3de4b4d95fe1eea5a5caff0f712d2657f87b6968f2bfc3da4b4596161d725a1cb0b0eb52d065858758967f2c2c3ab4b3d962e1cea588cb110e552cee588872896272c4c38e4b0796261c6a58dc70d16362c1c37f4b3996361bea59bc60109b52cd63008396966717f41c34b31851e183a597c1cf09961842596c28704f12cae11f8ad89653101c2284b2783b6083a592c8d111a62c8e26c81dd0c152c8645c8ae711752a5602580449607157c2b08ada95fb0ef4031860895ff1ec457287b2961b1f3c3e88b098826181c06684150c112c163df864b0f812c063f587ed161f039407686050846181a58fc7dd15da1f7a58ac09f0f0d2c7658e87970f0e2c5458e8b1916161e5c58f874d0eba1dbc58e87990eee1e0258ac7610c861d8a58fc7870e8618f43a24b1d963a2c7c585875f16321d4458a874116221cc45878b01160a2c245868aff15fa288c51086c095fb2bf43674aff95fe1b72586cb0d0dcd2c2658486f4960b2c143824b0196021c52587cb0f0e452c7e5858b19162e2c4458987730eea1d8c3ae874d0e9e1d1439e872b0e3a2c7c5838b030dfa1bfc37c86ed152a1baa58fc70d07b61c2258ec7770f092c6e58d86e915c21baa58dcb030dd92c2e3a98aeb0ea92c6658b8b150e7d2c5e58b8b1916162c1c581870f0e221c2437e86ff0df21bb454986ea96332c4c38f4b1796221cb258acb1516262c3c3904b1596221cba589c71715d21c62588c72515c61c9a587cb0116161c4a580cb0516021c0a582cb09160a1bca584cb0d16121b92586cb0d161e288450f86be961f2bf43664b0d95fe1b6a585cb01160e1c02580cb0516021bc2582cb09160a1b8a584cb091616287c50e86bc96172bf43654b0995fe1b62583cb0116061bba580cb0516021b82582cb05160e287450d86ba960f2bf43644b0595fe1b5a581cb010dbe2c0c5828a19142e1ada582cafd0d892c0e57f86d296032c045818a1b14321ae2581cafd0d8d2c0636a8aff8bfe1b4257ec5fb0d852bee004868900152be6004868700152bde004868500152bd6004868300152bce004867d00152bc6004866100152bbe002862f000d2bb6002862d000d2bae002862b000d2ba60028629000d2b9e000862700052b96000862500052b8e000862300052b86000862100052b7e30085fd0c352b762ff85fb0c312b6e2fe86010c2d2b662fd85ff0c292b5e274800695ab139c0034ad389ca001a568c4e3000d2b3e2708006959b137c0034acb8982000a564c4bf00052b1e25e8002958b10740034ac38836001a560c419000d2afe20b8006957b0fc40014abb87de000a55cc3cd000d2ade1e58006956b0f240034ab3878e001a558c3c5000d2abe1e18006955b0f040034aab877e001a554c3a900052a9e1d38002954b0e940014aa38746001a550c3a1000d2a7e1cf8006953b0e740034a9b8736001a54cc38500052a5e1c18002952b0e040014a9386fe000a548c00706fa0012547c00706f60012546c00706f20012545c00706ee0012544c00706ea0012543c00706e60012542c00306e20002541c00306de0002540c00306da000253fc00306d6000253ec00306d2000253dc00906ce002a53cc00906ca002a53bc00906c6002a53ac35d001129ce1ad800894e30d5c0044a6f85520022536c2a7001129ae0f1800494d307840024a6783be0012532c1b90001298e0db800894c306d40044a5f81a6001252ec0d10009296e067800494b302bc0004a57815a000252ac0730009294e038800494a301bc0024a4f80da0012526c06b0009292e03480049493019c0024a4780ca0012522c0430009290e0208004948300fc0024a3f807a001251ec023000128ee0028021000d28e6002801f000d28de002801d000d28d6002801b000d28ce0028019000d28c60028017000d28be0008015000528b60008013000528ae0008011000528a6000800f0005289e000800d0005) (q (ReplayFast.packedGroup 6 0x2dd2645c95312aa30d46454c598c0e115462c4d378c1e090414d8c7c9a6b2b8c02480449a672b8c03b805d008930ce302803118652f9e5728be698332b8c60c4c1d983a184a698cbcd17a934be2d285af0b3d34b60ca8b9096ff2b945bf4d2b88c204943ce879b07d63244052860294d70604329818494cf18445338a6b059534a630280ff0c8e0402693c3af15d6129429983ce9a4b2bac03a4d23889a181a690c3250c25347e18f86129a3b0c9c3094d1b8922182268cc48f0c11345e22786069a2b11443034d13849e1832688cae70985343e2b486109a1b13e43054af995f20d7a685c09b0c053426140860e9a0f09fc3074d0584fa183a681caeb079d3406291860c99ff2b9c0dd4cfd8a02182a67dc4fb0c1533e627e860a99ef2b940584cf5849a1832679c2510c1933c612a860c99df094c3064ced95c60112675c0950c0533a604b860299cf02643014ce595c20092671c2cd0c212bd657a831c99c304143024cdf81fe181266ec0fb0c09336e080860499b3040c3024cd795ca0fca66ac15d0c11334e0af860899a305843044ccf8ada1842666c43f0c09332e2208604999310f43024cc78ade1842662c2170c15330e107860a998317243094cbf8b9a184a57dcafb0bf132f62e28612997715943084cb98b9e184a65bc5cb0c2532d62e3861298e70c843094b1195c60eaa5a5cb4b16221e943d3879d0f361ddc30180a30f0e1e2c3bd8c7319431d843b180890c1d2c4658887871942180c3bb877b18e61d8403e8762996704a4658c1ab031532be07e8604995b184c2f2847f186132ae410845b104532a61138b8f04ad329e57d8360994b181c22a8b289487290c56e4c6f98de1c2a588cb110f1d2eee5dd89ea99472eec4f44ca196221e42633cc670e6d318e6318746993f00c4522820498f307bc0f981e718f2166264ec44b0c0d3186046813118c1326e4e685b7139d326648b821d12313186571823318c1325e438849d10e532564a9852d12a9324e1018a6704093246233812715be2bbc56e4c8f91462c644504c8d90fa21fc438887310ca197c42e4c8b8a5e187a644c48d0c11321e30782770c820a02642c20b0c66081a641c5a9189d3206045818a98ff089c13e4c7d84fa19bc13b4c7b8b72305c2cc4c798b72182a63bc61103960d0c1644c758c060274319809a9637038c0c98186962b0c5406d82ec9617109c2168ada963306bc25d8608962f06640c04b1d8286050456c4b43853e0a845a2c3bb07c12bfe303841117f92c36109860a963f10e421d8ada960b10d42188ada973b03045ce8604976b2ed43044c7198e22c1458f8b0d169a1f3457f8b4516862c7458b8b1916161eb43cd87af0ec21ddc58a87610f361ccc0498602962b1cec3a78b150ec61e741eb8744962b1d743a5875b0ee21e0458a879296872d0c3b587770efd2d163bb8b450f021e5458e87ae960b2c043fb4c719016202463887f9160a1fea638cb4d0f922d545ae8b1396021fd25a6cb4d16262c443ca8c71168a1e0a589c7ab16221e3c3c387a90f3a19143cd4b1198e21ddc3bf4c7396821d9a638cb4116861db25a0cb4118e231cc5888b1318de2c6a639cc670e7131c6631874898df31bc38383950e1131be3058c6f0e120e4c3834c6f8c0e1c2401d870695e322b457888ae98db237457788de98d723a447581f30c1d307e4bc8bcd12f530ae6158c1f0c2227142d689c6985718144e28305138d307e4e28301138d2eee5dd89e7183e27925ddc6111776279c61589e497772eec3094b3d940a2be45034c69941a2bec5074b4596861dc45a28c6316321d325a1cb4318d2319c59e4c6998c61d2a633c7330c06015439a4c6582b61822631c74315fa1d12630c04d0089317e30682290382095262ecadf18b72bac56e4c59880e113a628cae703da314262bc50d0c3d315630584f90a020e2c6258adf0a0a187a625c5031895314e2f785ab0b3531460e181ba989f1684354859a989b26c416e89b29897142456f4c498a92311e2d4859e988b30846204c43972a2b6a620c4ef17892a8e303844d157e2a8c56f4c3f8c2215ac351856c95632ac455c83e2957f181c5fe8abf089930f6112821f15b930ee30384b908162ff261cc60906a2302452dc60914b630de02d8adc981318240638c08986b254c4aa8bdf0a6a1832619c12701f530c630985c50d561732595c23b165530be0b18608985b166c34d85a298570ce4614cc1f0c21309e1918612984b184c2f185530b89308e2a5854d15b53086146860e983f175c19e8612983b174c2a185ce9837032c0ad4c198256011260bc4eb09da2b6a60ac07f01062b62609c2bf057a2b62608c2f105ee1872607c60d0a4a1a8c2934aad87ca2ab41f04c0d8a421832605c5670c2130260b3816094b7056c0af8a5b180f05a456e4c0580a6025a601c9b10b1a26ca600c5310a6e2b7a5ffc1510c7205525fec4490c0d2fee4f6835513dd2eee4f289e71776176c3064bf98c9a04525d6cbad0b892fde2ab855515b52fd6108860a97e7209c41e4bf190e205b44394bef8a5218325f6c60909720edc2408bb097d70b7c30e4be98afe1a9c2c14be787f20fca5f2c40d0af92f8e4ea8af513ad2f8632c818097bf254c138895497bb26c44d985930b2a2b7a5edc5c90d42173a5ecc93312812f5e4c18af313092f3e4f88bce97ab) (ReplayFast.packedGroup 6 0xa5c6434d51925e24fc4a58d509c2f150c6604e1585de18726efc1a91bbd384e5578ab707c5384622b8d229c1f07c40f68dd8955713146884deb80a637aa559cab315560f8a706c3b71609382e410812310453826438849f10e5381e655880f1691381617e833f15f1380e4a48956969b1ddc5a64e0183e207b46ba4dff91f2242a6fec82108d2208a51fcd0b147e33a26fdc60d00a209bc5e04df99042047c4114df792a609d44aa4df58c0a2b746c4802d1b6937ce4cd89a69be3128456f4a9b8c0e2bfc2088a9a9bdf208423388229bdb211c4274deb817e053a606c337065130064a98c0112a92ad65f78ab51819376609d813d15b135d6097813115b133e63058cf90d4a2dc268ac82108c2208a54dca9b1a2935466a88d751aa6259c6aa8c6d1bb137a63058bcd072233e26ddc609092e36ea5cccb9919d1379e3ce879b014a029c56e4de599ae2b6a6f1c94b12b533b60238cec95472a2c5438a9d154537864628b2f118d377e075817e963b183c043828d178a07c40f68b1c9bbb0a245e24a9f99922a7c6654ddb8b4a16ac30f4dd99ab2264c6ea899d1baf26a44da4dd5983e2d4c5dc8ca316ba2f3c5a54dd389322b7a6e8c60f1a0a19c45e24dcf909e21926e6c60b071a16e467c4b11875a2c426e5c60f010e0a246824dc982fe19440c24ac5958a2b0468d4dc7860e0bb26e2c421086e2c5c3024dc3832206940c24c29868e30a26e0c50f0a16187a68ccd190c1136fe040808515b12cbe59781cd0c19334e17c80330405335666a864d19a536f604080851b1d36ee2048d1a9b7304fc6ce4db7895e107c2564db58c0a337c3248ce09b6718340e4826d19e136c63028c931b12337a617c60902ce03146174aa1955a0f945508d9a9b5f06a40c54dad9a1a33e45668aa29b5710a42128ada9b530abc1568ad899ef02cc0648cf69b4f180c0408d92983308fc0408c189b4b10cc2dc85989b47081433282089b4318240b4805b19a92b4e6678ad31815367e257842b095934661d9849917a32f4434a8d189b3b021c6c04d9b8b12162c56f4b8d8c7633ba617c60919a218fc6174bf98c0e2fe45c64c058c06067c6024d998c1a36446c480511781365e013808501b233926cac1d919fd364e301819f009233a26c8c11702362e3a6c7c2bb05722b626c6c60505fe02fc6c5ccdd0c9e32ba6c4c11702362b726c3c0531a2536160e582ff0405360e15a8335065136060d4819901ae062a60cc05f00923062641c42b190535fe302819f016632ba6bec6130ba6152465a4d7b87a22c426bcc1f703f22b626bbc54f0aa22b6a563c4d11a212b2e5658ac70af935d64ad895d17be252449a893a9ae724e44a34d71923624b26b7c8f712112bc647b890c96bf2d7c5784d6d90ea221a6b5c875111535a65a888609acf212c4304d659096219a5a3cb4710792c0658088189ac71ffc40c4a959602204a5a4c7ff10252cee6338b3b10ed319e5a88c6710c52d465a88b4910992d465a38b51107d2d1e5a78b4710512d3e5808b4f10292da65718a2b16d22a52580cb57160220026b0cae300fe012c09e804498bb08942838511043e3172648c461024a32426afc5ed09b92eee2fb846c967b17dc1cc4c2b854a02aa631c35902f12d365a6878b18c630ac3d14b57969a2d5c59e878c97c72f8c5dd4c1f983e2eea6aec9ad1375356e4d789b89ab326b44dc4d57932a268a6aac9951341354e4b58b249aa325444b04d4f929e25826a6c95112bd352e4a7895e9a9324cc4a14d47922624926a2c9151249350e48a89269a8331ac4804b2191222c8269fc893164134f643788809a7721b44404d3990de220a637c84510ad31c66388834968331c44194b4d969a2d043b44b4d8eca1df25b2c9ff16c92d2e4fe8b6496ab27fc5014b5d93fa280a59ccb3910392c4e59c881a98e32ce4638881e96b32d644014b3996722c4c5ae8b5516962d343e54b3996b2201a583cb5910092d965008b64977327cc5dc4bbb93c62eea651c9e119452f8e4e18be2983f27045f14b53937e2d4a592c977164931b64ba8c6c97af25cc5eb8c1f12f92f5e5eb898698d7233c6354b5b919a2d6a647c8cb191d2bc64648af09643227c5904b63913a2d8a5b0c89b16c12d7e44c8b5e9677217c633c849169320ec5a8c825168f20445a7cb010ff92d5e3d08c62960330ac5808b57169e1f0c3cf8b4696032c043f74c2b8f122cf63b28778967f1be459f4c698dee2cfa5b2cb6518d22cf45054c6998d2284a5b2cb6518562cf45044c2b98d228425f1cbe313a630ac4e54be397c6276a5a9cb5313a230ac4e44b5397c62762592cb25183e2602592cbd7131531b66368c1f12fd31b65eb898898d731ac6368b2511b531b663688e698d731ac4794b5b96b62d4c59288d896a731b44724b5b98d623c2647cc8f16b62c9446b4b5b98da238a647cc6b11dd2bc65788c8f164a2352647cc6d11c12bc663588ec96432c845788c8f11552bc657888b696c72d8c5ad8c8f11512d6e57888b496c32d845ad8c8f114d2d6e57888b296bf2d7c5ad8c8f11492d6e57888b096b32d645ad8b4b0f8e2d4a5accb010fe5318e6318b5916a22d243e24c6396021fc259fcb3f18c6319c59d8b07167231ba62bc0350c05312e4b88b3112dd315624a860b0932126c24b8c55099e2b7c1c584fd1896315a5bac613069a))) (q (q (ReplayFast.packedGroup 6 0x37964958edb12513b1e76385b30c1535de6bb8de49ddf08c46ee4eed9852174c6794abd87d60fb456f4aa995522af456d4eeb8a921842529c603032a2cea5b5c60315b236fc5b54ceb80a233ac5298cee9dd318142578b589a4b0f441e98ada948f047408c861c949f29345278a471a493b9e2d186990b313b563078227052e3b52772c7fb1ac61814415882d1bf220345a44be1810e06645f081829dab183c0f38ed49dc7064c6ba81809dc3181c5828bfc95ff181c1c88afe9b5f04a46d74edf8c0e16d45d54edd80a6053a76dc2410c1d3b66145861c9daf065404381809dab0a1c6844aff8c0e12e457f4ed3810e31c2768c87102e221ca69cc60d19de18ec6784c8f8ba6323a690c613066e348269ecd3d1a7221c4439886910ba197c42d4ecf832a04cc0c54c6b945228bc59581d5052e098a647c613196a1a7c65c4e6587a20f4c5814b25964a39926aacb251aa92d865b08c8e96272c4c4174d57967220c2732ce651aad3786732899e96b72d6c6f08c6b12053b365ad88fe9d972d6c47e4c6d92d231b2755c08d1d553b265ef860d180211942318c8a9d8f16d418d86069c43068c3014ea995123aa2516ca2d1c41391e72386109d8b065404380eb1b5d361e30683431b0d39f66148e7c9c7f067c71f4ec38c1e0a5c0f38d069bd30a5c6f44dc588663712760c2f505fe0c04302842b189d35ee23b83ad1af533de06a8cf69717180c1448b8a96d3289c5b44e25950a389275fc507187a14446254e058522381275ec2ad047607646284d63960e358a75dc47919693ae60478bc49d6f174c3094e178c2614542f18e169d6b259c6364eb3982e182a758c39117f93abe2ac855318e53aa6754861099cb00e46724ead832e063430e4e219b1e3882755c08f15b13aa66cd83ff1a1d3a9e1fd8cd69d4b154c3094a519c4a2b6a52ac2b3056a2b62712ca8314fe11c47124d539aa63552524ce9d1d3e18725a7cb4f168e2fcc6fc880c9aa335441c98606948f291c524815298eb180c0278c7497af255c733ce6712ca2f5a66accd50c11293e5278a5502a529365268a5102a53a8e25984ac9d432b0c56f4e9f922e088c48c4e9d9232088448b4e9b922e19cc48c4e999806269c4cc899a9a43184c639867b1a413a5e21c85570b313a563028ce10c6a3362749c4310b6a155c2d04e9181be038456c4e8f8b6a3a36582859894d329a456e4e8b8c12216c64b8e8990ca21e25abc6030eee2d5a603c167180d2fae118833b06512fd60438e4c9c2b0bcc70a4c8d90fe323442d8864961b182c586866917e930762f18c1c983718241a88c1a989b26c44d98c4d17d53a1e302819919bd3a161038663040939f62ec8e7c993f324c64f8adc9d07256c740c9b512ce26a46368e7f9cca267265dcb9d197539f6306829300a633ca73dc4b3191139de73b86109cf311e42ec85d09cef343c3488cc695d32ba41398adc9ceb00cc6574e7389aa3442738c19f029d39be20f8cca9cdb241448f88f51add39ae3078289046a374259dcce9149a339a708c6070962384262fc821104604940938adc971b08a40e08b8d18bd29766578a5d19bd297e0a78a5f02a52d6630284010b5233226dbc4b51b6d354601d83950c15344e0158e2981c232ba5abcb4d16ae38a43c34b6f8c1e2dbc6ee4cf58c1a014c67a83430cea344a634c33b1a25312e5768ade9937326c6258c69124624c448e8d5098af315c40786070c0a1fec6fc8b59102e20aa6eacc9b1ba9354e6258d5297af312c5eb4b0798ae2c1a5afcde116bd323e6f08c8e967f315c59f8b3b11152d6e6f08b5a9a8337846a04b1398ae2c4a734cc5716b12c0659f8c5716012ce662b8b389ad3315c59f8d6898cf315c59f8c66952b2cfc62b8a94968f315c59f8b46969f315c59f8b4e96af315c59f8b56969b315c59f8b4c96a3315c59f8b5110cd31be5a08c6e983f326c60f4be399362f8a5a9cc9b16a5355e6348d569aab31a46aa4c6d989631b2592cc4b12da2c92733cc691321399663489929a5b06ac6964e6385d20c045df4e6195b22cac0ec82629cbf039c0748ad89cbb2fc443e4e5b95be366c26785809cb3146428d8ada9c2f174c70b4d8d8c0a00cc0cf8d8c978318341138b8f1781395e48b8c5d12313956301828d005233a2729c60b072216ec6864a6b8bea29aa728c1ed03e22b6267ac60d00a60d0c67a4e4f88fe182263fc60f051231fa726c19514d52f0e309834f1785392e06f8b169c9318242f284111a3536962fa8da498fb31f43074ca19942180a723c5431b36333a722c1ab00f20612721cb3f18ae2d3c5f98b471956203a720c04f02d2055a71fc0bf1c7d37ae1a18dea9c7f00cc17f8106974b183c1448ba49c7b0cdc0998bfe9c772c7c2cc4e39810e06545354c718c1e07bc719c28d175f2ebc5d34e37898e302a5a0cc57168238dc4068e351c6631c271bcb1318e138d66fc87f898d326342ac898e98af1efc5ce87c0967f2cfc62b8c689c672d6459c4e31861e0bb2717ccab0ff538b630780871bb936ce6fd8db315b938ae2f285530ba138a63ce80a30f35387670e85829c4f076c14b826a9c4b2b6c5fb840f172537766ee860e9c47182c2dc83911a1938860eb8cfe97572eac3034e1f89a62b6a64ec60708aa101c64e4ced80b233b270ecacf0af9386e1a4832b0651386630781f5190f) (ReplayFast.packedGroup 6 0x16847d38fb09f1f04647c74de19bc226a27c5c29703ce3e2a6b8cd710c1d35b67cd8d6c9f1b11c47c64c5194aa3142780c91712323c045e74e9b9eda3a6c7364fc1810e2c5a7dfc90b1f592e460d58b90959f3a2c5f8887894973624523829514953d3e30280331e9d2b5656a8ace9f5f04cc15d82b91f5d3ef675a8c4b12b534ae5f98f431a562082689c60505fe344a7ddc60f051a36f45d74fb9911a2d8a6cac08f165636527dbce01175d2be61458af89f6b00cc7c04a69963e308c2d04a45948a29a27d9c82b1ed13ea67d482029f6316743578598945b308c58285a09dd72ce417f8eeb0b4136560468eab1ca23652647c6130a92323a5cdcb9b14593ebe7558180945b2dcc5168ad89f4b3e7c7d24fad923a3db27d5c0331d0d38ce0f38e329f5308341004fa79f3e2ce47d2cf810c1d3e8e5a48bf29953014c6544fa18c1e08f4643cc870c1d3e7e0f9860e9a5b01e46964e838b3e1a742d14ae9928a395c57489211a963d9c6a9893d1ab2252c7414f9d97e621427cdcbf31acd30de1138b8f186d3e6614b8aff0c15312e4a989551bee312a6b8c29b011631f2656ccad0c253afe6b78ebf1ae1312e29b8c4a9887181c5828c429dc313ac3038c17081a3b827cbc91d1eda24ea635cc6b1d553d6e302819301ae3a526eac60b03a608645d04f719042208c62f8aeb1ee13a2e4288e8a9d073a0c6ea4d139a261812745c85b1d1621947ad4c3784d6099c0e98c369f2b22247104f9397e621444324f9186920cbc6134af983422be25f7c20b0c6a0822606ca551819375e6ac8e7f1bae3752690c61314aa34825d7cbaf0c1d3bf677e86069a470e346914ad795ae2fba7c7c19d19bd3e362078ea69e3b0fd42028f1c9c5717647154f8b847a0a3404382829f1301e40ca8cb29f0f2b6c7c2c3b91af539e62a985f50bc639e27c1c507169d3e0614682029eff13242b84ebb8c26176475d4f7d810e183a7b2cc171ec929860bf8a61030131d62fa8c7494b730bc52d4c6598ca18226e0c9171b822462555c4cd15553dee76b860e9b9b133c2838cfa96f308f45bc4f778d2a3dda717c80d1c5e181a551c60715463732717ca951c5d2b1e2638ac69ef337dc56e895304e62552717cbf31c5e3d0a57dc53d15f53dde5458a8f1edd2ba64a989551bee2ba46004f758c222a2454683ff1c8d3dce30884c91e75344626384d31a212b3e5678b4e9ee311842338ade9e8f21c47a388729edf366c2c28be9099e102456f4c9b831e06940c34bfb8b1e164430f4b4f8c162dc43468cfc9943063c0d38186979f141c56f4ca399462f3a7b0cf610c1d386611e8e189e873d0c6508b4e9bcb37945fd8c9a9c873d0c6508e429bab2fec6ea4d719bca35c259fcca11e862cfa6a4cde51a912f666f28bd8960332845804d6999423d0c6b44c6799423d0c6334a9599422a525a3cca11e862d1a5a6cca116992fce7a18bf296a33d0c6508b5098df3d0c6374b419e862d04422885897732fec5dc4bcf97f62f3a7b6cde5125d3dae7a188429ed33d0c4204f679bca24c276cc60f1db2187414a8d089ecb182c29d838f1a1934763098d1d0cb631ca6e9c4971ba53d8e29d8e229ec30a6c5ea4cd3851a334a6eccdd91b393d7e5f8885a9ebb021c3074cbb973a343c3578cba9eb721ec4238d669eb316a4215859a9ceb2ce42d48e750c092ab61c88aad1b593d5e30383910b72348a6b5cd6b1c413d5630280331ea132b62a98cac9ea7184c2ea8eba9ea3181405a8f4f85fe32ba6cfc4b308de367a7a6c2ff0401393e1a683511c9e184a7a5c9051d36241a5fdcbfb13da17ac4f74bfb97f61822646c86b19193d2630985f50aa632fa7a3c17302e22b725d4c60f03e60f545d482970c1631143014f45886e03743034f43906e04d441c4e5d8c1221744348e5c9e83183c043828d17893cfe309823d069e3c8e3098f231a3d29065208adc9e4b0d3c7924f3d9cfe26a279dc6110b12331a79ccd6d16bd358602f822d1ac13cde134863f04d53cd60ea8cc29e6721c40b788729e6306ac0458dc89e5f02fc796c19f1c8133d61498cf49e57183c14f807b174d33e603d8d069d673acc67c4b5799422d5a77fc85110ca3bfa632c06118c93ca6765890e9e4f01ec6824f25856208f46064f238cfe309a790c47508ee2b6a78fc5b50a82167a78ec43919ad3c6e5ce80bf181533d630681cb19e93b661428ed89c5318140138e28989709cc2988c4a9e33245c61e89189e2f388443c88889d7f245c75f891896c308a456c4b9183262e42710ce2116c12d7e7108b5e96c738845b14d3f9c4234fa590ce211641312e6258adc9e2b08a467fc1d119fd3c4e2a985b30b453c460488bc49e1f021c3014f0d8c1e08c41438c409e170cb41988a469d1b16e47464a4b84d6292c1314f09869a0d4c65f4f07832636ba6efcddf0c11330630985d90a2a3302782c611017a0b5c6714c95992a25126f6c87d191a325c6f64f03866e0d3411e813306513c0648b851112313bfe5f888789d432a7c7508cca95f30ccc57c4efd871a11646914c7588f236da526ca4d18e931960d58c649df705ac0b2861c9df3103c66b4e2b88e638aa77bcec705ca168277acedb19793bce6148335197d2ce618083050c2216a43024e21912e388444a4d579aae2ce4778881696732ce44174ef19042208c40786571019)) (q (ReplayFast.packedGroup 6 0x397a77cca7f1df13f667ec86129ff72a447fd4f6594fa3d925e3cbc70c153fde7fb860299b70be466d4fe19fc2180a567cacf0c2537366e6860a9dd70be47754e798a2a39e25e9c61317a6347a81dc613197e1ab465a4bdb97b6184a814c42f205134ce0958d329f0b145c7c2502fa05e402a703ce071dc92eb65408a850c26178c5d65039946a28c462f5037947628dc62f50358842311a7eec6030c0a3f746d38ad89acb00d46744dfd971e3cda7a9c5491ea53e8e6c286109b17362c3024e2f9c5e3e8a5d0cb671741407e80f86129743182c5d08637198932de65b861299ff06f467f4bf38eee180c3c38bf31c8620844118dfd1aca39b2819c4790baa32fa6c3c60d0396361a7b2c60b0b663d92672cce50b3940c62d480330c09371e2a48f58a017402c7724e5b8c2608f472d4c1198520cec65f4c9b81c6326c30e8c111b8d40be7d98cab1dc93e8e40686070c0a1fe46558fa29dbb065419d81331db92f962ab85b517c940b659184d704c940ae2a18610a053120c5bf4bff92b2399a603c19f180e293c05c8bfea04f04340858cc299cb1ac42cd4e5f9cbe3392805cb070c0e203c40b900aa04b213c72e886b1bd9359622d81210c0d2d7e302860300662cec6d84b5196ae2c1c40b8fb310a22d445af8d649f1f3e3c3024be396a62f8a811c5751349302e302811b005a302a810c2271e4d2fee5fd89b099b333643024e71809239c2806c299052a291a5f1cbe319462d72705cd9f01ae181262fc8211046317c3028cab0c0e382c8064a419b6a29745204f5f8262393280bd0170c1d2cfe1338bcd1a19319e0ca81291c8935965ab8b07102e3ecc5a48bf31aca211c6338b3f1ebe35aa802d005149d39c605f8e709df32e2477c4ca7853a0d2c6534f73953e3dca80fcbb3196940767698602a037180c0cf8fe0978f08645e350158c2216a42a09014a0332f646a550179b7e2f1280ac61107fa162c61f4b4b875e2d2a5e3c1d3198939ce2a28e729ee718446cd8ccf1ee62f1a750cea1199d404e30984790bb232da527cc07149e2b72808c3e70d1e0f8a807c0eb05d940360908adc983b184c28a8c1c9f0f2ddc7c34cf7826e33da805ce07201338d47d94d35827234d2527c04f149d401e4278e899d123e52703cd631f66381c7b44b4589662d12802c167017a2ffa801cedb190d32de65b86b31969400643c8b6299b72ce417f8cdb1d053ffe2ac85989ffb161434a85809cf718242f48e7a9fcb3b2c7f24ffb95120ffc5a54ff9895212ac2cc4ff780660a346734bd197a21822562c61308fe17947a44e0d946628c451a8df4955f24847b34c89822e3a527d5cfab0c092a6e303860908222a6c6448aaf1a352b2e30484b908222b2c7064e498c1e2c747e04e0d9c1a32225d8c6090bca181c2088bb11c922a6c557caaf15893fd65438c009fe70a347614d7f8066037c6bf4fbf8c16241c64c8fbe958b160c70e8ac515bd2d961f58d029a571e1c6954bb997722d925b9c34f16e60ca27f8c60b09ae14ec7294c6d92ae31b27e1c0791f853fbe0718be095173b344874e73898e39ca669c1ef19a52d2e2378dd309112d765ae8b4a9eef3ddc5454fed8f3a2af43cd4feb88ba117c30f4fe985a60b4468f4c738d0231ca563c54b158d3f0e0cc80d71f853f9e5a68b489fcb243c7f1c9211ed52b3e11e8ace9fc300cc1468ce89a933e7c5d74acf869a347a6b2c847109e35945674c23929a256a7d3cfb11f4e13b46114bd58c1e0a5c5ea4ceb8c0633ac3064f1d8aae11d478e4b5b82663b5a769ced30c1d34fe69f8b5a96432c845ad4d419a7e35025aacb211a812ee65dc8b5496bb2ee45ae4f679ece35227efcf67127d3dae7b3893c96272c4c7b54d579aae3daa5b1c88f16c53da64168f689bcf17ac1aa860899530a246544ad595aa182a770c5b31dc137466e8860e9ddf3bbc3074fcd9f9a183a793cf270c1d3e0e7c1860a9f233e443094d118a8a3442563c513158d3d8e7b1860a9e4b04b47924f0385563c0a554ceef0c1d3aa65468ea8971b2e343064ec582523b12745cf9f09e13cae795860e9f973f2c3074f8d8a8e3e3257cc30315f132ee65d86109e2b06fc78a4ef796723bda59acd5116692cde5918b3696bf2d7c7454a9995322aa273dc40f1cf534ce0248d329cdb1e743cd8e6d1bcd374611882891ba1310e7638d510c6e310a5fdcbfb136539ee30483bb1cf53f7630280d51afd3c1e06b8f069fb7036406a8ad89e57079c1468f2a9c43183c11e8f269dff21e46b54b5f96be3bfa59fcb3f1c41320609f81ab19013f6619b8a5518e53d9630584d71ec93f5e0c98133030d3f566a5894b1aa6256c75a8dd7934a18444cb8c031bad3f4e5f98d649fa306ac09f8dc89f9f2ce417f8ef719b715043084cd999b218c466d4c5798ae3da2772cee51ed13db648f8f6c9f9b079c6434fcb847a35c27e4c6050332037c7aa4b5f96be21e27e3c60b07223b842bd8e529f8b183c11382871a0d38ce719860e9a572fcc69588229f8706c40c54d7b876e35ea6ddcd191b762b7a62dc613047a3c8a5afcc9710b934ae3fd8d2b0c0935b66b68b5e97bb26c44d98bdd05c60b8462d4e6d95de2af2605cdb519c22e746054ad5899e2b542c24f83899e3e0a5e7ce91030133e614d8cf89cb7184c09f8f2295172a445458a8f1cb53c9e14d8f269f4f) (ReplayFast.packedGroup 6 0x2f963038b0515ca29fc3078be5081a2dfc7498e8f0b6a2c8c2c18e1d0ac618445d8813f1d1641a458c8dc9011a023c6288eaa9763181c30484b917612c5e2de85c10b862c5c3048ec715962b9c76d80d71c92180a565c607159612e42da8bb09d8f183c7818edb0a2a146435585bf0b822b9c5d48e591d8e2a6c28d8c171d1a181c77180d7069a183c0c9813315f23f5c67b8faf1942060419481b31d562cd46ca832f03b2292c5978ed91eb629ec17d830d19763fbc16d81ff15e93fbe30280d7030e34a40d98a469dc7183c771808d19ee3942771c0d715c2183c0f68ee29537183c30581e70c163e843014ec795ce3b6c30180e31c912c563048b1505da181c7638acb09722a6a58bcae7162e183c7f78602962f146c2df85c115ce180c09f860f010e2c5c6ce8f450c0e31ec7c5860a988306647f04ba98c0616fc28d85191db6183c0438ba90c160a346208b0b1fb92b9e3078ae7010e180a573cedb18fa2b9c30284270c1e36ac57390870c1618142de85c10b8616fc28d85191db63d7c53a814305320a546ef8be719ae18445ce82b11e060cdc7928e1b17d2182483f8a610302385475682dd19c529d676d85190a3616fc2e185c10c0a421c3058ae71b563d7c3078299052a2b946bc8bc514ea3b6c28c851b0b7e1704843860b15ce36ac7af81331bbd29d65f3861102660ac47928e1b0c1241fc2d98a6103023e6470a8a75208a403a6efc40d081e377c3034f5f8c06183c5728c451e823a347288f5f0c0d36ae843860b0c0a16fc28d85191db636ac301860f010e31147eecc711a3d2b9e843860b0a36305c28c8605161616fc3018ed31a3d421e3078f8b0c052ea6307829718f9421614481ed00662daa770c3d50c06183c11e8ee11fe73fcc3074ee18c1e08f43058ee10bea16cc8428ba91d2d4216770908507a20f542fa860b20be10ac3028f45182e3c4c59c90650c1e180c14690870c061814019828d16722b9c0f88fdca10f067c5af4ee18c060f54638508587a20f4c5c486030d1e0f5430390850c160e4463885f50c0e3b8482d50858c1e079c7d05083890e346a825cf9f20954206307829b18fd40861449020a0ff03ac0778e9b95fe181a686cb2f19a5332601a8033199138de30885dd1c6d2a7654e8d0c9a33182423784b31a313efe7df8e9b1f593a3e2ab8e8e9adf184c11e8c269edb3eb47b68f4b1add361e30682931b0d311e2a08c46a0fb1754639507b979a342283cc1e717a9341e7cf8d06a0ef127c0b68608a0eb254c297895496eb34cc7284b278c160a5c5934b378a92313a521c607101a32ac5214ac1a04a3ee27c4ce5d1bda21a47c4885a95872b0c5608d16979f064c5e74d5f85860b147c04e2f9c5e359a745ce8b1abe2cda514ca2f1452184c15c8b749a8b3e7c59c82e71859386670c860e99ef0aec67b4d439a8635147a5890e95ff16ec57f507396ae2d22521c8171f65405e3078e51051a405a833c60b147228ec8334ce799ce324c5215071834a06b430e4e378c22151471b506f825206540c24a4199ce2cec520506d90d221f26fecdfd126941ae30180870c1d41a62dc8eb0a0cb17d48324dfd844e37f26e3c5f51b8d2f1e14b8bc6a0cf0a5c5d05065963e417a831c603010e183a6afcd5f09e541866cd8ffc979316a45e44f099c9e3c225e9c613069a2f4a65fcde7069e32fa59ac08d011e3aac7288b2b19fd2de65bc8612998f180c043860e9cef32ec73b8cc71672362a55dc6110a9a2aec6874cfd8bea184a54eca9d19f92cf659e8b349eb308647ac4d6b967240c41014d699ad22fc46b54f8d88723e3257dc5e7096e16c457d503ba076184a82fcc171a3d30de14b8c369743182c0f38ba0a0bb181405f8f4ea0b710cc730c5b50b313ac675886069837182460d8e60970b0cd45c250598c06021c3074d85852600cc6c25057965e072c6634e31856e38c2586cec70b662c32743cadd1b1200b47435055965e072c3088d9b0a86343a7acc1c5041139861a88e6099eb33d43064b458a762d125c2c34d17092ac61c88ab0a043408430750519db641447ac90550a32146c58585490b52167c30786031e823f340f881ed0c1616e43038d750c1e021c72650559f3e3b6c7a086029eb3183c82885f50a92320c30582971eb23e7c76d8d09051a180a829cd751dad41467698602994f06b41888ca69cd71454735860c9cbf020c0148e5e963b183c11e8b1c9c7304cc71c4ea388fe3a8a6d1c5530b6a1682521cb3b1486368a827c0e117c140ee2a4903aa09b181406b8faa9dfb181c2dc8efca097183c14d8fc4978318341448bc09c630be40f48e30a09308ac65a503b8baa40ea823c60f03de3d02822c30906261872821c60307aa31c2820c60f03ea2f5281fc1170176041a5c5c23d1de92b4e30884010b522b4a787cf0f1715334658c84b919a140f67488b169a3f154c2d9859896a32a0453e8e3b8aa616cc71d4d77957a02a2563c4eb158d31ce3098c73184d2a0e2d9860a972b181c1c885bb17292a165428a83173a02fc6bb86109bd7067c6f54f43851236ca66cc6050176045c66c4ebb8c26396475d4e2f96ae38ba720c129032a3902721ce431e8618127f6ca8f151a3fb2589cb131042355c73487fb0ff219544114b0f961e03c2599c603006a2cca7b9cf730c092b2e34d8aca968f2d1c5a84e5f9452)))) (q (q (q (ReplayFast.packedGroup 6 0x183c1138e2d1b3a358409d8d789d47184c72c901296ab146c80950798b663a5a7f2c4f7123224147f250338c26150c8194b3d967a0e22678c60d03960cd46784bf38a8e3a9a541cf9f03ce2a0c2cc4d1b8ab23d1417585989c0730c458b85d09ccf399c4a28e029adb182442e8bf11ad9401e5f890069fc321947c4cbf11e2d31a60298c68969308d43074d4191f2350268ec3351a392bc647d8af0976f17945db4f07979a33ea64bcb171a212d861168b6098833104301507d985241f2780cf011932182a7e2cfc50c1d31de3088ad91b5202dc63b4f4b99563f9c7cd4ac1901a2b027b5cfe31ed63d2c4854c858432321272dc613069e396a602c603051230127b4cc171dcd3ece2fa8cac96af2d5c7d98f691de241ca674c149029a33a2772cc191ca137b660c8e509eff2b7c6cd8f7e9f872fc453b4e359f6638d45a64fc5852e079c7e24e439f3638d47214bc78c16079c5e34c378236045c61b4d779ace397253bc85b1f3529e653c8a771aed350e304885d17e23a2643290009e6723d47f18f6b1cae242c81b8f3311f23e747444b4d969a3ecc7b48ef11fcd2b0664088171ed2290c3fd8fe698df31bc5604f6b92463daa7efc9231fbd3d9e4918f669d9b3b344884ecb9d96350a6a0cecb12212d8e43d8b629f2b21ec7ca4b139626214a6b4cb1310a92d065898b409aaf355c4294d679aae2152721ce431acd358e721885096af2d5c6b14b0796ae2c1a5a6cb4d1ac53f1e30385b51f8d3a1e06b8e86968f2d1c6b44a8594fe2a12573c34f15cd40ce8198612970b08ac5c24bc98a922f2272fc1eb1cbd3d4e7a9861295f717cc57d4f6594fe3d92739c5131ce5420e47a902e9a77021c3074b2191ea40ba7a9c5f51ea52c9e30581e7164d2b0669e8ac098eb399463a4ac195822c82817d02f0ff639a46ab8d3b205e1fec7348d57210635047e1902f210635043fd8e691aae181430780871bda183c043828d0c0a1fec7348d5716ae3b9442a8c8d192e3c1c4068b491f12038406f8b2b1e4d37b63038c571e0e216c6f64fc3908e214c8128b571dc934ee69d8d411cba1fec7348d5710aa2d5c7725083a05e1fec7348d5721062d5c772502f8c1e40bc6ab8b07169a1e1c589880d1cd21fe47e18e011fc140be5a0902f1a36211c5f98195108e346c83c8b551a8222147518ed31d1d3a8e42d8ded1da63a8c5c986131906184482c8b571c0e402c3fc80d71c7e183c80d8109028e062a5f9c6091a762d546a0888520da21545f985f516ae36da5f9cbf30c1d40be4298d3d1a824094817860e9fc30a340438baea05f021c3bb8b57160e381c8178a430ff206647f080d703322d5c583906d1b5e216c434887d10e2382476881451cda3f0c3c38b0099032d345834bf38c2604a40ca808717e62d343c38c811966290c73487f901c2037c5ba4db7960e06548058a431c0e1fe406b8033083e11e46db83d520860f4c1e8860f19062c0c14686111d8231e481f8ce697273b4c751860f051a021c5c98b4d1c0e402c3fc85b901ae3b3c0848e3f175e18447cf854120692e4e3078087051a1e1c0d88ecf01d2039c5c08b831a0a39440508d349d47290c5ab8b069d1f41e45aa88851a3610ac7478847085611bc25785f519063a8c732861107a63b8467a8c311d76122c5c94e8f9d1e2bfc3034e8f8c1e021c0ca86131b5e3a3c0748b8318323942640c61300f206546408e8f01d22e046998e511705320e2fa8549190541e684190790c1e2d5c0948b071c0e290c6ce87f897e72c1c7038a431b3a1fe25bacb8317022dd2836c60910ba2fc48364b498f0e2d343bb8e07169221445f98d2a9d1f039c6d74c978c12216c64b906c990b071c6424d1b8c16346c0f3860e9a37183c146906b175d34ee42e860916822fc469d50839682215469e506385fe40fa6f6c85510d237b283cc85b0c122d0469d8d3d192e211c4294cbf8a8632fa573cde71e9142160f89084962f2c5c2df851b1db62b9c72c843b20f2417c8238602a0f3182c307906b20f12e56303842f17292b9e58b8ae70b7e146c28c90632106346c58f8f070c0e2e5474790410c15346e8419063162e146428d8b1f15ce3e7c5ea860b1e0e2e52841d063162e146428d8b1f15ce16fc84180d701c6181c5ca8e8f0c163e7c5ea5083a106170c58b85190a362c7c57381930c12103c2de84b31a3629fc54281331df2418c5d48edb14fe103c542860f15f23a5483c8c7d0c1640345ca4ef9865e05d40aa5083962e146428d8b1f1dc22b9c2de85c30b7e3b6c841906b0c1e180c7f9860b1b722e5630384b51729420e30484b31d46103c8418ef8962f2b9c58b860f01ae04cc76b8602962f2c5c573851b0a32181c5f28eab07222c142dc8c3b0c1204fc58d8b1917293aae5738be501c62c5c572860f0b7a17042e185151db6182c14b904103ea02340478eab1a12304c0ea8b150c16038c7184b15962a07d414b813f194e3cdc5b98a6f14e229cc64d4b1585f22c525f2cb1717522b9c2de85c10b8616fc28a851b0a323b6c5f2834d0c0e2c145728a7f0c1e2dfc7498e8f173a2ce47cf8e270c0e16d42068ae515fe41a41c886091632345c09f8dc9011a023c7558d8f19fe064c6198c389c4f182c14b81db1c4e04cc5ea8c6b1a1229bc046808f15fa0a2c5cd8bb503fa33145d1830b062e0b546218efb19a1) (ReplayFast.packedGroup 6 0x3ea268ccb5f0c1a17d43078553164e2a0c68c86030c0a00cc1468d5108f23d4430885d5197e30dc30280330aa617d41c585b3189e3bac6b58e751b622e7482a4c378c1630dc66f8b391dee368c5fc4ce7806616cc68f8eeb1f492d7e30280d70aa617d43078603164e2a0c1468b5f0c160a5c673860f0c0618146dc8d1899cf404c76d8d089b7f180c019828d038602ec6df8ce696bf17d43078553164e2a0c3018605051a16cc775906b16bd2c9e30786051aa203745938f511eba18427a8c60d044e180c3028033051a3d4470690631e9e36d48428db31b2e0b0478a8b6a964f10ec30284390c1e346430185f51b723a8a68cc6050c06066468c86090bca12cc30286031aa211e4593838b1b762bbc0cc8d51164e16cc2fa8cad0c1a180c30280330aa63af406c80dd01aa2a0c0438eeb16d93af675e8f5d0c2134662fa8609195a18342a985e51a32180c3028033051a3c042fa8609195a154c23c85e51716180c3028033051a354406e8dd50876181406e84390c1212cc1c585b31b763ddc5778d990c213756305829703ce37546da8f5d0c213c0654180871e020e2c2d98f6f1f453c067e2860a9b6b18146cccd991b6929066a48ee69d03180c14681c116d52f8e4de89dd17c6258c7404b278c160c645934ebd9d7a3d563028603051a00cc17f8f551b7e290251dca3b14723c62543ca8715123c02548ca8f15223c02519ca3114663c627aecf5d01d63d743018ffd1b8e035c3024f5d9ffa180c7ae8605203a371e3098c831b8e3d4c3058f9f1db6321a7aec6030c1e3ff47ae8f531db6079c6434f5d9ffa184c7ae9061160e375c301860f0c160e44407881720120e3c1c589051bf2175423c89dd158a40ec7a4894520a218346bc8ffd0c2627746eb860f0c0637e4305890507160e3c1c8880f160e205c80490611eba175456284791e9240ec4a290510c1a0a2449b8d770b6617d42a18963137a320c3fd88f520e6420c0198e3f1d962f647ea86030c1a36140f681f11bb13f567ea8fe51f06383c6ce50518eee2c1c6bb885d0b6617d42a18edb12c6175430190510a32146c72c8ea70ff62c7c1fd8f1d0ae641cc47a81991dd6300471f908300660a3452e8caf1d963ca47938e571cda2abc3c38b471a9623e44858fad1fbe252c6f28d0d19a60b1c6874de5980626f47d382c71bc93d763078dd71ffa184c305838f20c2150c2ea84791e9215e4753860d1db63d72753c4790a32146c72c8b1f1d4d3d7630181991eba38b409d9084a0c33ff47a94b5991ea3b3282acaeb20a9375e3048ffd0c261754562503b8c2611e481d50338c2617948194fd5932e25145ef8fd4a01340245ab4b378bea2cda7fec1330c06183c1468ffd0bba23d46eb87870a822d64301860f20c2182c0f38fa096b3181425784010b5210ac5ac8a9f1cde2a4c5998b3d071216cc5dd8ccb0b66181421584af16b22a4c20086030b52332454f85410c1e0a347158f8d18e6021c11e8f7719d22f0a665c60919963b4c5e44ccb99962b1c57284751e3a37b47bf83af16f61824307823d069e34241308cd49997277c30487770ff2203c8398605085612bc20085a91996180c6648a9f16ae1504601860f051a258c2ee9083047a3aec1a78b791e7e3f344d28c27132e2b4c80a8c3f1c6e24141d78fed0b0e3c842448d630676306467484a31d963ca449a808515da2f6460989bd15d1418630190610c1236e430750618b660e3c1c585410c063ff43078f8d20c2183c7c68e2b071e0e2c01985410bba0d346bd8ebb18b62b6c68c84c71b36066473b50619b723dde7bb8dd3096611bc68c8bd120c20edc70f4ebb8c1e3aec5674c738c0a180c639860f010e31c46414c738c061814257860f010e10ac20085a919920a3411e8ce918e535ee307823d15c635ec58b8a29159e0aec80b4dd78c1e0a347104de5932e26946f28d53122e24646eb82251f792cf630284af080216a42158e6f167a3ba27fecffd0716183476a860a9ffb183430782311ffa18143018ddd0c1a183c1188603010e2cb26eec5410b52021c6e88ddd0c163e7c2d98e82a0fb40dc7364b3d95262cf45994ffd8c06183c6dc8ffc9f07182c66d8b93040608146498b2f1f053ff6304846f0c1a183c11885410c0600cc1498d190966366c76a860b0b660e3c7fe907d170a3fa477085f51d1e179470581991b7639dc57784cf165e2b446758b4f1b123e7c74a8d6b1c8d3fa6306860f0462180c1498c731fd228a45e98331065a0aec1678fbb1b7a405c7cf90851a0a2da40258cdb033a0a5414c825b0c3a3c2c67781fb15e93e0e7548f8315be2bac6c48d289c8f2e747234f5d9eba36025c2cb850c192b1e5638e0695a71844302842b0b5210045698ea09d770aec7728fbaa0f3184c2a985f520f22d4475d4ffd8c1211bc2d985411f1a3ff46db8e1e9edb3db449d4e35902e38d281dc5f520753f8642e8fe10c112f560f3906b17a9358e6408d771c7e37e43fc8d631a8536de7bb8dd3076e2f42737c605088e39ba71fcf9d1a852bb6576812108d5402e7d68fde9fcb13d47f24ecd91f23b327b5c60911ea3ca47b58f8911f13da62d98f689c0f0e3c7c34b839dca2e0a7f0cf9d1fc13f4e7ce8fd29d13213c7444cad9c5632b25c9c0dd01b6347a747cc8320d62cb27d9cfb30c2538ae2fa8b171c553b367668f6a9af3)) (q (ReplayFast.packedGroup 6 0x39ee30485e908de39ec2598f850c163d9429d85b309ae305c5fb8b771f0e2a745558dba99e3183c77486110c1a08c41448caf010e341412e8cf09dd332bc81d860f1dd236e43078dd117a23e7c0438e2c97a318242378caf077612cc5e890811f1a40ec3078e7315f634947fe808716860a340f38ba69c5b183c1468bae9ba332bc307860d1ba23e7c81d82311c593746306860f010e32bc840903b0c1211bc1dd84b317a2374457dcafb0a82182c2d9853b1d06169c62a4ee99dd232bc307903b03ce3e82774d0810c0a10ac77485a9080212bc657903b0c1e182c54f85590b663ff46238a9709d63c8478685dd16f201ec040808514aa14ec55b8f7296f34204302842b0c1616cc623860f1f3e0a345d74f0d9f3e40ec30682311e812a7e30290810c16320c2158ee9195e40ec30785b3188e2a5c2758a9f0c1640ec0438f0c953f183454f8609025a2de254fc5dd0a8218142d484af080210ac54f8a51151e0eb47fd8f7e956f0ebc1da8489156e4042840c60f1d8a18242378caf21022aa43068e171ffa2d1470c860a968b2d141ea8c70a103183c304846f195e420470b807b1ec207bc3075081a1021832554ccaf0c1e40ec0f7808715512a3e5478b4a9493292457b8dc09a3b184c1188d1c995f32bc7698602a103183c03d9080995f32bc7e2861317aa183a61acc3520ea3faa657c60b1f8a184c2d9860f047a32bc215901320b2183c7e28613047a180c58e8c7d1e823c8c12f81f11a6a3f62809c611188e3e7c7a086029ceb066473a4cf9851a33e2657c60f1f8a184c11e860b0c06021c62286050332035c2d98c410066336c0a58cae9fd73fac7644f8183da3e027e2cfc50c1e404c113829703ce0a1c68450138bea3f14306860f20260a5c8358c7c9f0300cc17f81c31f01419e0e990669f8b17d430585530b663f143078a411f8a180c2a985f50c16183c80985b31dce021c6224a418c1a0a1c82c8a40a02708f412090129f8b181406b86030c0a182c7e28611006617d42ea8479206632fc2d985531aa236145a4829316aa3e7c27584ed1f4a2ce47758f7514d2412c5ab83d1146e016c137902d04ce2f3467d8c5d0412415c2538aa096af182c3018d8516aa1fec7348b571ace18146fc8fc50c2217d42d98d5120663e947758433101e41cc7ce8c8d167217547ba89631f3e2f7c0198b2111ea11e44cb8553120a251456286050c163f142fa85b31aa240cc3018d8516aa3e94775843909da183c6dc8ea2958b24dc56286050c1e36e43014ac5958a38fc7658f2917b2352c6a98be3022e338430181990c09338605c8ce099f333e4307504b8c1e01ec8254be39e9224dc305861105262d245ef8c03132e18142d989451e323f8c4a5895b1d6a39fc6ad8be3134a408c2bb905717de317483d8cfa9f4b3e7c2fa84790aa618442ea8b490c0a00cc65f860b0b663e947428b2f1d5236c451b805b04de31747834db18c0a00cc1498f9f033236c25aac5f508f2154c7e286110baa36145a49033197e182c2d98d5116aa18143018fc50c2236143078e030c0a182c2d98fc50c22336c2fa8b511d2e11e42a985d51b0a2d243018033206632fc6a890791cb23b8464b8e3b162234a457e8d91167d380e49b87fb1cd22d5c6b38df90aa617d482d880f20e63e74646860b0b66336c5ef8b2111ea17544cb89052066354423c89451c062b1471f89631d963ca45ec8d4b1aa62dc408b8faa96e33d2449b86050c1616cc3088cdb05262f7c0198c03132e251478c8fe31296256c75a8e7f1ab62f8c4d2857716e230f410081c51d0d2d5602d826f167d380e6dc8604967f40b459f4d858c06182c7e286110c0a16cc8198d510bea18346c284eb09da183c7018b3914d236e45aa4e038c1630847cf85530bea11e430885d50c1a380c3028033197e3e941028b2f1d5234a408b8c9f18ba016c680843917e62aee2b98aba9a03182c30784ed0c1a16cc2fa8c171d4639641d6823d1a0209d4783d02d1e0e099a6c2c60d0c061814305903320f236e43074fc58c06181430585f51f8a18346c28b930c063f14307860d044e0a246fd860505fe33645e08a351d0d36167cf8d849f8b182c2fa860505fe180c3078fc501aa2e4c7cf8fb5006606646df8d8a9f8b180c307860505fe3f1451c8df51f3e3ed40e181991ea937d6819860b0c0a180c3078db920f13f1630282ff0c0633643078fc51f3e3ed40e381991be93f16819860b1b7241e2656cc211a0d2e9614b8ba4a06740cc30485f5195a18348358fc496932d2482450338c1240cc3018d9f0c1d40ce30286090bea32b430685e50aa6182c23c860301ae066481986030c0a066406b85f5195a18342f2847904563bcc308860f1c5a3e7c8428f13016639d2819d033158a3bd43088c2905fe33647068f430c1d3bce306822b0c0a154c2fa82ff1de633647068db30512183a7dfc8fb12163efa6a8cd510c06183c0438f691c4a17d421580871a3e3e7c6108bae9c4b182c0f38e25047a321a7b4c60d1ed2079c14b8ba49ed3180c6a8860b190633d43084b8b988a347a712c5f52006404a6cfc4790bea021c2a98d9f0bca32b471283d1171618347b482891d86182a5e0c60d00a62f026a8c6050c06066430186050066183c14685531aa217d45938a831b2e2d7c3068d1901aa3a045b58ce70c160a5c0ea8cc31f9e) (ReplayFast.packedGroup 6 0x2f847078bae97c32eb43038c4d0c26182430780870c2240ec5f084370a92037c82781991e62372475990850c1a33045ec8f6295871844043860717c210dc14685b907222afc5618dc9199e343c7078b2f1ad53d8e2958f629ab340646ac5085a10a2dba759c60b0a76181c1c885b908f611f460b8eb31ec636b47fb8acd1c262acc1da8ab1157a340a626cbad0c0a31343078d49010e38ca6a4cbad0c0a182c307808717b22eac6a44bd99f3e2f626a4c6090252183c3048bad0c0a181c30585b90842352411e834f1ba6311c308828d1e823ae47728a2b181935266a48d5b0c1e182472d8bad0c0a1fe47348a43101a3974303860b010e184c6b48ed31b4a22141468b211f722ebc65781f11f262f3463e823f179a182472d86130c16181c6d2888512c6181421085b90b3217c42cf8b3911ea314c6978c47128a0e4470885391916376c5fd8bcb15ee3e243c3806103560f641ef8c1b1dfa2b5456f83dd1a4d3e264cc89352032354c30287f91cd2290c4068e5d1f721844482860b1f123ccc7358dff134a3ad46d48bbd17ae25247cb8e9d1cae3c141a08e9e9f27182c5d686070c1e16e430486050842396c76986131ab636944b185990be2314c6978d691a9225141c88e1119163e4c63387869f272eb430386050842182c2dc8c471332184c30786091cb62c843fc8e691486203472e8da5110a3ee465789352032354c47a861110ba24140438f931f123dac6ff8a87134a394c58c906e9ad3184c4a2860f0c12396c5d686050ff239a4521880d1cba181c30585b9120a35a42108cab010e0a241138bdf1ac240843c383911c223f9c71f8d3f195e2d4c6238fff0b3e31d46298611133217c447a8b3912c6372c5d788851b863ae4794829903da3e245458dff1aa638145248af320163f8475a8e7f183e2d746518d4f1e7a31dc4d24e05833638126a4c60f0c122eb4303860b0b72181421080870c1a089c6b08d49069e2d4c62386111dde360c7284d498c1a2d4c309860d175a1814303860f044e0a2430585b90842021c6a48d870c212d4e3078087044e2cb26adcbad1fe2181a5eccc21175d3cce49a86050c1623d448287f91cd2290c4068e5d1f723ca442e86091fce3e247998e6b17b23ad46aa8f3d1ab535266a48c489683328c6a78b4116a52d960178225040131d663a8da49ba7183c0438c7096772cec64f4de39cd62a246f14ab5965e2ad2729c60b0c0e16ec729857b1d613d2e30287f91e952a8e303860b072216e425c8aa31b5a374c1d98ab116c93e2642e86091f263e226f1c945126a18346f18d3d1652312a735c9351d9a37fc49a860d1bc634f47358c009fa73f9c7e94c4d8c0e10842da8c5895e72fec5798c4c9f272b0440686070c0a1fe46558fe71f252a5654a87871f3641f47214a8b920a2a2c6a54b41968237ca7dfc9351f7e25247fa4b41980626626b4cd6916812d665ac8dff17b23e5c4a48e5f18da2ee253bc60708663a6a7e9cfd31f1229dc7ca4a3b947628cc7a34ff5926a3fd27ffcfb11ffe347c68e4f49972a305a6a5c9051a9623d46ff4d599aa6356268ecd1d0c213ba63088997180639fc7748f4897732f5c5928de11aba307c5dc8ca31a9e3a645a94eb98c1e07c475c4af195e23db2717ce2f192a3d9a652c611132e300c6524a8d8c22265c6018f3d1cfe3d2272dc5410aa6396c3084ff59fea2a345ff4fbf920a3efa7a4cc1f1a9e3d227fac9350c1a2f5c7fa8bff920a2ffc3054a879bc63ad449a860d150e3cf47cb8c251292307c5eb8b5d1be62d4c6514a8794662a1c5ee4bbd9dd2309460f8b5d177a328a5eecc0117ba35666f18d591d6a307c79e8cc6994b39fc7748c1f198f353c6634bbd9a9e2d4c5de89a51be5316662c868b19493a7e74f86089b932c6425a8dc89f873f4c7e14e359582320471a4b53936e2d4a6a7c9b516a5307e4de8c1e9ecf3d9c6a74bd997b2353a6a5cf671a952abe5578d4c9c5f3d9c6a64d659aca180a721ce431c5d31be7dc8c6f195d35161008d4517dd37c663e8bcd15593f864a28bdf1bc52f6e30985e30a86174c28a8bda95233f8c7668a3b15223dc47f05077a0ee37c26d0ca310c1228e46d0864d14b52ca64a48a331f2d2e4621b8433172130d63038c01186a2ca27e1d0011f862d8a7dfcfbf1275327630385bb19393a7e74f8a3b146641c461c4bed8c0e18245f68bb715022e225dbc6070c123a6c5f68b04955b181c556860a9713134c5c485bb176d2ffe5eb8bff1bee3afc6b94bab8c0e10442dd839109722eaa72ecd691cb938067e48e50975b2eb43074d5b937a356a676c0871aea2b645958cec975b0a345d68087175e021c7008e4c9cf335141004f4999462ee25a9c9bd16a539ae4a48a871f2d356e6ae8d5a998f328c5ae4c259aba39fc5de89a49dd3266c7744caf91ea3b2a6adcc1f136a2d745a98ca29cff39fc6ad4ee99cfe26aa72fc94d12b9353e4a58d4e9a7b252c4ae4b41968234f260fc9dd183d328e4ee8ca2a10b42143014cf999f2183a634cc690c19419e833860a944f289c72f4bad975a3ba43098caf0bea11e46128cc71cd52eb677486130aa617d4657860b08f22eb4612851f0bc63d2473c860d163e3bd46638b2d1cfa347c12e8cac9dd33ba43088e7b195e33c473c8e5b0c1d3e166768ad89cf7183c0438caf19e239ec307823d1fe5))) (q (q (ReplayFast.packedGroup 6 0x32441f48ab907d63c3c6074c099cf2343c5278dcd191e18246ba86071956181430980331f6230847cf854918122a8c81b8821192640e464f4dcd9aea181c65586051a1e184c30585b900663ec461084eb010e3e7c73c8edb0a36341c5828bcd1dd6324c10283911b9a3dc2527c087149e3b6c7f94a4f9cf2343c64786091f623e7c30985491812174c5518d750c0e32ac3028033051a293c65586051046208451c82191eb2324455a8bee949f317c81ccf2f1cf2343c64786091f623e7c30985491812174c5518d750c0e32ac3028193206e40e44108c5f1ee2293c7208b9d01f22b5c1258fb49f63343c73c8c710c2615246048d750c0e183c0438fb11a1e184c6ba860718e2183c14680870a9230b48188cab0c0a0c140c98821206e079c59d4fb18c1616e46e28fb09a1f3abc3074c718c1e021c6384ad78c22132456b8d0e9cf3180c30690372072014c73c8d450c2637ac09a81290c1217948158b8f19e60a243074deb9a8a184c6ba860719561814551860d1bd618442a18e7900a6064c6f7903720722e3c5228cef1dda2cbc69c8a3915d63dc46cd8f3b19760c1473a8b8d1c52037c60a4d459d5e183a73cc60d044e183a7accf59038a086473c4d398c1a35d430385491a722916144860e9a73317c3068cab0c0a40dc4108033038a34e45228d449aeb35d43058cb50c06183c75786131bf218142a985b31dce3e7c5b04c098c2604d40948c310bca18226bac6030c1e021c7194b618c1e0a340438bae996b3b4c3014cb98c2632e465a81351bcf379c2f28da0982b30545b08d749fc73abc3074a3b9d9a28ec7f14a958f0e2a5251dca3b1dfd297652e817d18113abe30181331d5e39c43018f8b1d5e18140198af9047a2f146348f1f0266021c7e585411b72021c3058e3917b218140198dc51b4a16e45268f911ff240ec63e8b3901ae0a5414c8f8f148d36e63038db901ae182476781b3034e3a0c11e829518f93a0e5238f91162e17d42e9847f0bca1742738c611066e39c2757cf1f178a10ac30180871f16182c5ec8eaf0c2215042d485b31d053abe30180871e3e3e2c3058bd9051a08f45e28133066e3abc2d985990bea3ae463e8d6f1a42097c69a4e39979a31f2526c5b917b2167a5e2c23d0c06021c1468bc5149a180c14680871c722d6c7cf81e703da182c6c986051dca3c7c3018aa31c72181c30585b916b6295c71e86110a8240d2772cee517561822526c603051a3c7c0438e3916b629343088e911f3e079c0f68d930c16181c2dc86050a8240d2748c603051a021c5e24d938066364c7484a4d8c060a345518f1f026606540438fcb149a01245e28603010e04cc71c8b9716b6079c51e860b181a3f640ac8f0317d9293619b8a4d172e298c1468e390c0e371458c8b5b029e297c51f8d0b1aca406c72a8b9d14ae2b743028b0f15de03d40798c2b18c63d5c22a8459157a29e483b80a902ee29b477282829eaf3d5c666860b1672079c6424c698c0618341448aa300a6021c099833b046233cc6348edd1dde3414532825b04b231845f58a59202d3c7e301823d208d41de0b690770c11311e6238f1f0c0a3a440598e749ce32a8c0ca86051f92417473880e11f022b62640c60917e221744238c811aae41b47444c119546180a815c343205630425a6cb4d0c0e20346558fd29abb06543028e9120b92e965d2860e9d132d347444de19bc2357460f8b4116b93ede3078087051a3eda6f4c28d00a60d0c63f81cb14be37a45b28ca89aeb35d47c25025908e32046ab8ac1204a203430386050ff232ac7f38fc29cb339646be4d298c0a067c59c90311b15291e302861d148e0bec6944c698c1a0a246344f4b901a3d2c3034fe19fc2378e6ff89451bc52a8e551860f010e38ca551c60f154608f45d64ec98c0e30047648d22975b2eb46b886091fa229dc3054d719546183c5d68fd11ae2183c0438c709ae3021c3058c450c0e10cc2dc828d1d7235c463e8b83179a2b9481d8e231a4a2b247fc4fd19546183c5d686071fa210dc5ad4fd19546183c11e860f010e182c6228fd10c122a8c5d686070b7231340cc828d00662e647108c7d179a2b346f44fd195462eb4303860b0b72313430780871fa204fc8278dc51c962e046e48c45051a3b946988f1115592a8e5d68607154610cc707860b175a3a6a551cbad0c0e183c1468087175e07c40f68aa3086e414a551cbad0c163a6c7074acd9c462b345518ff69c1f18240948e0ea077181c25a8aac9c1f383c309903b0bea183c043860b17b22eb43038dc50c1231340cc8dc918ea32c40718d1e98eb183c14680870c162f645d686070b7231c45d78da518ea07c47328fc9165637c2707cc4d0c1e1824043903b1f02306481e503b8c12183c043828d2076383c5d7503b8c162eb430383912076184c30885d5132e18242dc8c4d0332183c0438dc51b922ff45848b210c1e021c62686130c1211e48278e4b16563d0460c8e5096432c846018e4515ce3192601cc030c0e021c30586130c12371414688f50b720e446e48abf1eae2ff45ec89450a922414406878718e22b046d290351f6239744b18baf110a413c72587fb0bde17c47288fb916563f9c7648ae31ac232bc7948c7d126a2f345488fc7134a356281dcc4d0c162eb430986090c1e184481d85490baa2f841ff8ac297c318243078087051a) (ReplayFast.packedGroup 6 0x18140198b0d15ba400c65c4dfd83aa37f45ac4e3b988a33f47f186070c062e2c6c68611196e38ec5828d109a533f8c30386031b1a1844302819f191202e406e8d2919c932de75b8cb69fc73f8c6bf860920b604a4730505b832a180a730cea51afe18242da86031cc210cc5c58cfd0c0a416c58b8eeb00663e7c53e8e610c063a9467e905b1f3e31145c58605006610cc2da8eeb1afe18248238d8d1b1618445ce8eb7205232dc63d860f18320a5c51350478c06183c1469047188a398467e84330b6a2e2c3028eeb1d4a416c7cf8603162e183c7da8d7f0c1200cc1468c93040a086c603824b126a258c4068c9917e2211c47a902f0ff6217475b8bdb196e25147a489071a8e3cac3c38ac119023f9c6e78f291dfe357c6ff8997201638bc7f08d531f2e3ad47748949151a2f5c4d28f791e122972823d0470c2129f63058a7d184213ac5d98d5d1e5e33f46228b951cb13cbe3088f2f017e337464f812516f935763018c45171618140198cfd086616d47758d8d1b1618445ce90291cb13cae7958602a08f39845c586030c0a00cc67e84330b6a3bac752905b1f3e35fc30482030386183c3098603208e30646ae4e619afe18243018e611efa3dec0bd860f15463f042da828d18322ebc5ec8a2b1ca139867e08e610c0632945ec4aa39afe18243018aa3035232948374aa395462c647bec6031efa0612551cfc1154639843078f9f0c06021c1468bae95472a8c4428d7f108e203430486031c8a1e1c71a900711ea40bc589906d1f723b2c4cc86111f822fc442e85b5188a3dec68f8bb70c1e258c043828d183238cc5d7860b120a3e7c0f68e010722327461a8e631fe22f3c6f489451e9624d473590191e72355475a8fbf20093f063018421086e18147e0860e9aff183c301828d188a35fc7d9808717ea41340ca84110b6a31fc6e28185174e2c640f38eb10c152fd68268c451afe3ecc301860f17ea413430185b5010e37147cc504d9f6e180a6bfceaf0c1d289e3058a271afe413456c81d5204d322630280b919112df63038391096a2df261acc3515123b22803c60910ba401a622cc450c2233d43014c45988a182c76a860c988b31143038d75188218143018c831f6e31fe3018bf50c1d31166ba8c45188218142d486030842183c63f8087149931fe3068c7f0c06182c3078087174931fe301860d0c16183c043867118fd35d6757860e9883180c30680530c1e021c6204eff9dfe35d47cd4b0d843600dc1028b0d19b53a56302819f0172045c74a8f45166d29f653e8a7f086a417a6f4cde90c1d28ae5158a2f188d40168028bbc9f4f3e9c3014a4d949a180a652c0870c1d2ef65de8ca49b4f203c608884716252a8e5518602962f2a8c3014b8ba08e184a730ce610c25379e6f38612995732ac3094b37966e184a7bdcf7b0c252efe2f286129cb339643094e3b9c76184a641cc830c2541968328612a0bf417c3094a85950a184a814d0290c253bae77586129cc7398c3094a6b94d6184a582c5190c2531162a486129a3f17bc3094bb78be2184a69dc4830c2532de30984850a3632da823d0470bea10ac3018d3b176e2f6468f4bb78c06182c69d8e32a08f3b4c30150059d5e183a6bfcd7f0c0939862a98e6097672ecc3094d5f9546357c8024b1f826a04b465b4d298b5234a2655c6030c1e14646558b1f0c16411c60c8bb6a08f411c76d85150c06183c0438b1f0c16311428c851b1956181c58285b9177e2ce44828b8b110a2a8c423880d162606544b18945162e35d468f85ef0be2369c62488f50c2234dc7a08c7d1f6e40f43c38bcd1f3206146f487f918b20e4471a90251fce2d345c3906d163224d47648edf18de3ca46b68ecd1bc6352c2bd8fbf1d6a2c944d28de09b4f411c6558edb0c062e2c302903d8c1e021c7a08fb703da40f258fc6030c1e021c7194b8b8c06183c5c581e720052e2e2fa86030a32146c3038b050c1e021c76d8b8b0c1532ae82386030c1e021c28d85191db632ac2fa8b1f1b4e2e2c3054b379b1a18446948b369b4f180c30780871c6532ae301860f1f6e2fd2823cedb208e180a7bdc5f51ef535d63018fb71aea184c757860e9aeb180c6ba85f50c1e2fd4043828d0c0e2ebc65581ed0c0a2f3c0198da69aeb180c6ba8607195618140c98fb11a26183c65586050c2202fc019905d051a40da689cd750c0e32ac7d886050c2202fc0c98d131f92183c7c08ceca06f32ac302861105fe40dc4108c5f193e071c7cf8f4d0cda299c30585b91a353ec63078fb1010e293c5988c711db6341c14b8dcc98e331c46878a4f16623ec47cf86130a9235d43038cab0c0a40dc41080331dee39e46878c8f0c123ec430985490ba62a8c6ba8607195618142cb8ef1147239047b884c91e353bc67788aa3108e2c4c73c8d0f18e2323c8368d750c0e10cc4428fb911ea18245f8885d195618140438b910f0e38d46e78f171a8240bc7658d15206e39b40c9843720ba265c01989631bde300478c8777180a2a5449a8f3914762bc45578c231aa63ad460e8e671dd13bde77b8d750c0e32ac3028033149e2cc40438a529def317c64f83051dee313c5e34a4f9f6231c468786130a9239e42e98aa31aea181c655860510462084527860b0b7213ac2768dcd191e35f480f860918120c1407b80f91dd628b46968e41088a110c54c8aa7154a)) (q (ReplayFast.packedGroup 4 0x183c6558b9f1fc6181a5cfcb9f1db618245df8ea51f6e32f25cfc609173e04d46558c7f1fc6181a655ced30c053b6e3078edb195618327dbc603010e06547db4edb9db632ac6224fb79f6e29aa76dc603010e3b6c5964eaf9d5e3eca752ceaf1d4932ae7578caa977f3abc5df4a6b9d5e29aa5cfceaf173d32f665e8eaf9d5e183a7d9cfe30c0e31143018fb3171633f43048d8d0c223adc71d8f9f182238ec6228fe30c0e180c5c58d8d0c223adc67e8cb70c0a00cc75285b3182e10e469d8b371f4e30c45428b2f157530463058c11163e400c3014c11982238ec7cf8c451fc6181c3018b8b1b1a184475b8cfd196e18140198fb31d4a183c1468c190b66305c74a843916ce3bac1024c19852e180c146860918321814019819f20ce32245b38ba115ba081410481d516722cbc7ed8c0a991318146448c2f1fb6043c0888f34982338ec7cf8c451fc6181c6088603171636343088bdb128a23d4817884718ae3ecc42e8dcf1b4e41b43048bf120023b2c75b8cfd196e18143fd8ea5101e28c451b8df719723b6c5828cf90c1e258c3c38c191fce3bfc6f381290c11379e6f38da11e5a30c472780b31a762ecc4d2906515c2182c4838ad919320a5c6fe4e3b9fc631145c586071c76182c3018d8d0c22183c0f38eb719fa3a946949067051a) (ReplayFast.packedGroup 1 0x180c65586071da63f8a655ccab0c1e180c7578cab0c1e3b143014eaf9d5e04a40438e4c9957)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004001000000000009000000004000000008020000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004001000000000009000000004000000008020000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004001000000000009000000004000000008020000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 87, 122, 156, 159, 204, 218, 231, 235] 0x88004001000000000009000000004000000008020000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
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
