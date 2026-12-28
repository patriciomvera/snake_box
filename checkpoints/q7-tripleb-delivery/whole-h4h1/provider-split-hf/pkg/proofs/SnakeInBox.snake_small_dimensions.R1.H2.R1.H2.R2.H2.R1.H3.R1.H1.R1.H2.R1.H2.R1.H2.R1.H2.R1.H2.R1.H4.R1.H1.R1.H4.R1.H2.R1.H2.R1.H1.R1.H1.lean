import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee17c2c857) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433863) (leaf 0x12689c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x103175) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf61742d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1742d855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x6d05a)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a232463889)) (.fork (leaf 0xf21a432849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f89b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21742d855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19a31461845)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba15426845)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a859) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x102169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf617c2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11018f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b42682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0xf61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c456891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17626c4581b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234467891)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d44a835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63dc79873)) (.fork (leaf 0x16626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x1622bc56831)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3945686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1a233448851)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213425845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d436865) (leaf 0x12581a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10c17b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a22c448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf617c2d81b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc70881)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea2d459835)) (.fork (leaf 0xf61742d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xea19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45282d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ea17cc9b905f10c9659e8b50863322dc61588bc85ff212442381c885fb1ecc54742fb8c962a2c3d98b6a85f326dc0e441f783ee2d9a17bc7fd182e1ffa179c45b16e10bc622f8b7085df2db44c18c3713010bb65b58b430f6622ea172cb6910862ca443d42e192762a2a16ec3bd16d90b6e4218b7482af055c3b88b7285b317845ba42d7869e0d240e342d58f0a0722169cb670f061ff2166c1d30eca1ebc3ae42bd886210b40e541f183e22d9a155c98518662622154c995131e0732153cb6d12922b0c4c042a58976179a151cb7108ee1172150c1170232072a14fc90d14ca289214ec9ad1362072214dc98716d90a6603f80ee852f2dc41aa8242852b0f0c1e481ca8527402c80d420d841a398a148c20d1cc10a3e1068e5e851b083472e428b841a396a082c1051ae90a260828d72850f04146b84285820a35ba141c1051ad907b60f68d66850307b46b2427f83da358a13ec1ed1ac109ee0f68d5e83df07bc6a4427983de351a13bc1ef1a8909d60f78d4284e707bc6a042718446339a137c22319c909b61118ce284d7088c670425784123312108c2111969094e1088cb2843b0874653422b843a3292101cc970456080c644425184563212127cb5d0ee509365b086c884972d74356415996b60562124c47916e1091e18c891316e509164918a54848711bc22e423f86620ed211dc74d0e9e2e02117cb7312162994513422d9216299449b410d821a2d8a112ce751cee087e492833316d9083672b80011cb1082e03f807680930e240248390840b1c245b441ef9a7a074c69f41ed9ab635740f5c78b16d107a66a58bb91a9904166b481db1ad503f668880fd1a25002e0058d231a22344c0f4800b0442088c691810519ae339c67c800b1a4a340468541e999d62ec467641059a2634446668ba7199d002e1168105044633a41108cdb043e332c1088cbb03da07ac0f78205041607a40059019202e312a005c00b18b107a60f48c668417082c6384205840a31fa0f7c1ef191d07ae0f58c9e83db08346564105844608841048211043a33f467f8ceb19da339c66b8cd9199a333c6638cb5194e041410181ed190e32246418c77027631d2082cc971922324c0828224845b3404687422b845631cc0e78c74845707b463b42258e5e2d8a111ccdd03aa337a110c209043e3322104c2210446082410181ed1932326c6498c871912320c63b813918e9088e10e8ca88443084465b421f843e08741068caa843f084465c421d9942000c6514211995e0744658420d83d6082464e41eb83de07ac64641ef840a07bc63e420584160814637420b8416083480b9015189108360058c56841707a4632420983d6080c64541eb83de07ac63d41ef840a07bc6364205840a082480a9013188d08260058c54840b07a4631420383d607b463c41eb83de07ac63541ef83de080c80990111889080e0058c5283df07a463041ed83d631a40f681ef201e403462041ef8016313a0f6c1e918b907ae0f581ed2022403c62141ed801631420f5cc5f03d32d7c62d400b96b63132004c0091802002a0f3c00917fe002a0f2c00917fa002a0f1c00917f6002a0eec00917de002a003c00917a6002a002c0051722001a0edc005171e001a0eac005171a001a001c0051716001a000c0011712000a0e9c001170e000a0e8c001170a000a0e7c0011706000a0e6cb6116ba2df20e5cb5f16b62dea0e4cb5d16c22de20e3cb5b16be2dda0e2cb4b001506d659a800a8367286400541af942e002a0d6ca11001506a64998006834724bc00341a1925a001a0cdc929000d065e47c8002832723dc001419191ea000a0c2c8ed0015060e3d1800683031e84003417f8f3e001a0bec79d000d05ee3cd800682f31e6400341778f2e001a0bac795000d05ce3c9800682e31c5c003416f8e1e001a0b5c70d000d05a636b800682cf1b5400341658da6001a0b1c6d1000d0586367800682931a8400141438d3e000a09dc69d000504e634d8002826f001c34c8004826b001c34b80048267001c34a80048263001c3498004825f001c3488004825b001c3478004823b000c34680008237000c3458000822b000c34480008217000c34380008213000c3428000820f000c3418000820319bc00440ff8cd60022075c65f001103a631d800881c716d400440e18966002206fc4af0011036e255800881b30d1400240d586860012068c341000902fe19f800481770cf400240b98676001205bc2ff000102d617e800081670bec00040b185f20002057c2f7000102b617680088157061400240a983060012053c181000902960bf8004814305f4002409f82f6001204dc1770009026609d8000812b04e40004091826e0002043c135000101ee099800080eb02e40024073816e0012038c0b5000901be059800480d702c40024069815e0012033c0ad00090196055800480c702a4002406180ea000202fc07100010176035800480b701a4002404f80ce0012024c06500090116031800480670184002402f80be0012016c05b000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2dba1fdc3fb16dd07760ee84b687f30fe45b7458183b61e922bfc1d100ed00c60e7803083e707cc5b344ff89fe2dca27ac4f516e513ee27d8b7289f313e45b944fd89fa2dca0c3c1db030d078e0f185ba838307045b2457b83762d92036c00300d906de0db8b648ad706f45b241bf837e2d922b3c1d30eb90bd600382f48ac7289c5b9455b94522dca2abc7ed16c9154e3f48b648aa328ac5b943bf877e2db21dac3b516d9153e5798b748a972bdc5ba454980122d422a3c8bb16d5151657a8b748a872bc45ba453f8bbe2dd229dc73f16c514e60e886e88a6b1d0c5b145338e722d8a296c74116c514ae45e8b6a8a271cf45b14417916e2daa13bc8b316d509b60048674843b2dcc557841707c5030e13b80c31a6234cc6948d271a02047c6888d171a0a08746758ced019303245b840c384da34442898d011a0a087467580c319d906e60dc8b648a532dd459488430899032e06680cb038d149e6d688131b5d149615e83fc821f043c5b1452380b6072a290cac50a2f2a3c61c8a868987130c64a426d84da346a19bc3371fbd145619b8fdc8a2709b468e44af895e3302253c4a719a1143e01f805d071514361328bbb04d114267dc8ac71f750f2e76483cb1d95141e6ff88911c01141678c89e51e3514066ff88931c0102e61c480b9071513c640f821b039a00140e544ef9c7a0b7c71d44ed9d92265c76544eb93de2e02274c87b16d1116e5b8845b175a1192273c0ef175603b2270c8df1165137e1c88b950719137602a86c516c5133e54f848283eb07d45b344cd88c22f8c22d44c595960fc4543449d96e60c5430484f681ef03dc5ca80f287771ebc3db81c885bf2dac1dd82df11c62d9a1ddc8e716c50d1e24d849d16c609be383873884af0d1c5ba422396ce1e1c1eb422196ca055416181b884130eec5b641ef8f8e1f240e441ed96e613042ae84f683d3073c35341578f861eec0e4415582aa055c5b24113813202dc0e3410596d21dfc445887e81f72d8c0868ba50225033e217842b16fd002e0f484c5020a07b41088d5903de09bc12b800b041208841118d391a4e34ec6758d0101f633ac69380cf197903ee6628cd9099a33b46758d291a4e333466780fb0e4a2d8a266cce719aa339467d8d0b01fa347a12bc25719ea3404684426f9a0209bc6858d21001634ea262c4ad1b0507a66cb8d95098a36140f48d86898b08446aa8281051209e62568d80842309e4262826d1a4208441378d0c898b34dc1368d1b1a22344c69a8d291766349a136c2111a02342210ec20319e10846101825719ed080e13684c5099a084410e84c3040513362578cc2898b129c66944c3898a130c5b18c910d8a324a262cb6d098a130c5b18c930d863242262cb671926016464844c39922015464944bf9c92001c72544b99d06001474244b59d223a4c1ac8b70896712cc5b18f4d09523d2a259cf4b069e3d32224c4b308922dcc7d78ab31f6112ce5b28faf0af23ec2224cfaf0aea3ec219bc3371fb6105c7ec433796e60cdc7ed84491fb10cde19b8b7489633fec0f38ffc84e3400c004900484df095c67d8271094e088466b425784de12c425782568963129c66a44af997a023465f44ad9aee2dac3e58d7889572da43c388d911050aee6ff82bb1c01129e66680a3199d0b965b4878711b20b92250cb6f06120fea24fc1cd03aa072a248c88d11160aa2243c00106a2121a247c9a3170112365b6898113161ad423f81cd13362e0223fc99908fd121e185830089072a3c61d8a8889033e3c2938f9088ff267c0e6447d953e2a3223cc43708bd11c649d8a9d151911b65b48b630df61cec0b8888088d32db45b38acb05a611b448f846888db0fc44c0446985a6072222fc949068111565b98a27186228a2229c3e707ba072a228cb6711d21e041eb444f9e323c6c1ce89f516dd11365ba8aef187a2bda225ca89183e2a42224c5f9088f105c5b944458bc62dd221fcb75164e2bba21bc47716e1106e3da8b6a882f2c2c2fe8b7481ab0e440248b7309fe13dc06a80a50395104646682c716c910365b2818d08132d940a681f9037d101e15081cb007a03e21f8c945128e072202bc0c116c5015602b805516cd0fbe28e851f03950f9626b84d5038d05ae5b1873d02d61ce21f1ca2316e50f8604580ee87bf3e3c5348f9087b727c44fb81cc87b3098c5ce826687af1ff45b3405780ae1b1c5b643d18c962dc219bcfd91fb60cdc5878b6e877b2014601880287732dac46d884311710ede30483f287670ee45b643b19b6637221d7c6fb11010eb66028742822304445b143ab96d61ea445e432796d223a43808849064d0ea63c0887a874f2d9c0fb8bbf03e10e9652b8c3314b50e8e3b3875c87431e0c52a439f9f86078c7e2439d9e3210cc78d420588b62dc2051c0a3040a2d8a1cdceeb1e010e5e7ab81dd1eb10d6e7f2835a872b116c5b8436d899617721b2c88516d10d7e48c81cc83cb07947f7435b83ca3fb219dc33b16dd0d4e5318a6117010d3e50784a716d90d1e2f28bcb0bb90c6e18d8346869b2ca43bf8a54868f24445b943458f662d0c5474327864e2da21a1c76b03990d0622e8b70867f20d43ae433d8bf6178a19dc3f717b20fe219ccf8f0a423e4219bcfd90c163f6a0f2cfe903ca3faa19ac78714a90cce552893b0f662a2a197c84d10960722193cb290f0e) (ReplayFast.packedGroup 6 0x1b2e06280c7038d0c5e123831716dd1b262b2804107111b1e06280c70cc91b160e486a503d11af63bf85ac8d6f028c04e85328d672d942bd8bb703811ac65b78313085a0fea356cb650172197c2bd46ab84ee30642c746a78452089c32746a58f7a1ee40e446a3892e030423346a18f621eb40e4469f8d5607a234ec03507c11a6e0a2816d02791a66062866c8d2f062409e46958f7e2b2c543469387162f5c1c7469182de05c429d468f8f5a0e8a346c1cd055224642c2468b96e615442ad890b0eda0732344c9030b411a1e46287b3117d1a1637d888d06cb0d9460a85a68d07299453381cc8d032d940fe867f807e06ea33ecba107f113d63d98a9f15250f8616183e0893b2dcc0a98573062a12745f884f48843028c38184208cf70c241804679806a031c0c580308cef0cb41804675829e06fa339cb750bf608a4222467191b62da2337cb750bee089c29f466d858601f4077466b861a0c02334c1f903fa0af2333c18f04ed0b46168858e8ccb134c26881c68cc72d942b981530cc306dc5e081b88cbf07e40fe81ca8cbb022c1f94659862a15cc1c446578f662a9424142c7858e0ee2267c7b3099d19565b282c3028a06e2329c71f0a71193e1b38369038d18f648e85a08c773c94793839d1e1a3bbc77c463996d61ea446285468c6f1f943e685468c6b0ae412f46339ee23e12147cf651e860a3a317cf1d1e6116fe77a8f0e8b773bd478445b99d9e3b8a2dbcea31d7112fe7518ebe896b12fc25a45a99c0a386a256c4ad1bdd13be6ec8dee898737646fa449f893e3722139c2731b4912e66c58da4851709cc6cf427f9b16367a135c22509de3b42112c22509723aea112c22504d609fc1458e6c844b0894752426b898609ac2df8e32898712c42dd8e1c896312bc2dc8e06895f12b42db8df0895b12b42618dda895b127c2588dca893f0a0c2568db4850709cc1418da084170744105427384f609cc6c643dd87ce26744d383dd093d11265b587bd11be1c84459433f8f72074c3c18769067d0e7e5a486cc85d72d1c46842e9968e1dd2128c2eb05d105762d4815c82b718bc0ad42038406345c12884af1a5d09ee101827b0892346219bc39f066d17261cf85c88b8317042e446319f1a3e7a316cf8b1f3d18a67c68f9c8c4f3e2c7ce46259ed63df2311cf6b1ef5188679d848e8c3b3c5c79546199e2a3caa30bcf171e51184678a8f288c1f3bac781460b9d8a3b6a303cec71db518167628edc8c033b1c76e45ff851a3aba106ce27041917f6714820c8bf337ec70845e59bfa384a2f1cdd11bc9002e0058dc08bbf002c6df42038bbe080c67945df99de341a138cff304e10a267f8827085033fcc7fb42799fe23fda061c0c31b51094e0618da68017030c0058daa8423094c6c740c38bbe09e41448281018608446ab45df84a6364a2eec2531b2109c67fa827083cb3f9c0f243379fae0cda2e4cfd5066d14567e985148b8b3f4428a439f9f5a0e7a2e0cfab073d12a67d484a889673e9c25444a79f46129a247cf49091d0a467a38290872f3d141cb84b31ea10e5e1cb8f5c89df3adc25cc2251d410a36739828c850f39c414342859cde0a1225ace6b04fd089614584b5097239a41128e78897312e474344b5896a3a52106ce39041909f671b827c84eb38d413a44bf9c6209aa145c5bf051612fc71784ef1c7d12fe25f8e4c8b7f38642ddce030b7337b42dbcdd70987371c258cdb1095b3674141c2731b1109ee696825084e712bc256828304f6353c6958272895b12b46bd44af9a2a11266778d028457320c1154293990208aa138c29304e212c4800427184e24022149c293089212c47ff444984e2401a1cfc39f1f8211247db439f873e3f2a254c4a91f7e11247da44a9873e3f22253c4a71f7a11247d944a7873e3f1a247c48f09663d52247c3971ec10a4614884b31ea50a461cb8f5e851f0a3c2598f4e851f0e5c7ad428d851a0a3c1128e80851f12e4747428d896a3a72143c287051a089473f428d89723a32143c4b51d350a161428287044a39f2143c4b91d150a1625a8e9884ff09fc14282251cf50a1625c8e8884ff12d474b420d841a09fc2778e4684ff12fc72a427d852209f42778e4484fb12fc7294275851e09d42778e4284eb12fc728426b851a09ac2778e4084d712fc727425384a60a1c0618d5304fd094e2568d7e84a30944142827d04ea3542128c4ad1af908ae13584a7095e094c1158251098509267a082491e7d0d3e1a784a916c512364448b6d111a223c445848d1232073435a898508fe123a275cb750c3e1772227cf191e36113c27545b583a21bb437444f196e2125c266407783a201f403b42e1954a0b821d1c1d307450c960e8807f00ed015e5b88a09140e015c231400980120c9217dc64905f50b8e16f82e2845b001411641bd9032084c6948d270e96049427841bb96ca06ec5da81bc8b6717845ba431986322daa2d8c5dd16e916be2f28b748b5b220c5b445ab90fe2da22d3c88116d1169643e8b688b4720145b343f387e62dba2d0c00111f9167e5128b728b3b001449b459593022db20f3c1e70cc511962328b708b27118c5b8459188c22dc22c7c8b916d5162e45a8b6a8b0f274c5b7430180020c02155c2ab16d916164c58b6c8b07260c5b644f7930a2db225bc4f716e504f60e9813c87eb0fd45b743f787ee))) (q (ReplayFast.packedGroup 6 0x179a34ec473018e1a72280cdff1c02140444c8b8090c7383c6f48df287671a0c52d420996da08245ed83b290bf1cec38981cc871b05140e14219871a2f541c54215842a08645bf48198a5e072c53788188a1f02e428781ca90bb3cdc7c3829110b70c6c7bb4859960e211a42bcbd507ed213e5b7831310932dbc1fd8b9f07e9211e5b7848501160fda41ec8db09d120a64148b7290772d942b2881e905720e45868afa9053167c6078550904b210c5948afa904727dc3418821800610f40e5481f808206e240ec03d0f5d0b9605182e49037052c13048198006073240bcb73062a035240ac9210b41204e09382bf01d920465b381f3173207d2407c145101b0b0c130480b829612da1eac3d516fd201e165826081c7233401e80ec81c303840718b7e900b00f40e546398c722daa2abc7a90aad18e646c8638900705542b54801918a23242bd47ff9d662db47698ed509da3a7c2db467d808215b41c4421b81de01a407842139b5a36bc109821b03951286184867d09411ff60dc809f0af514b65b18513181214b2050c261014209923d8c6c10a251e6e196867a81b303640e544dd96ca1dbc54f855280b3016426e8b6c8f1f01c4034825e8ce72dd43c7867307c91e3e5ba85fb0b5d09ee101827b0ee6344234fc7210f621aec34f462196de022c30483f28a1317ec1f9449f83b607321e8c3d10a8d0a2e5b8846317d61182123c2470f361682115c78f1b3208ac680828b16ce0ec43c4849e84231e3c6cd8b6716ca361c39182111b4636da124c2490c410a3e7b18249051d129e28484a6872f09241cb45dd8f1e177225ac6e709690a163738284850f1b9c14345ff8dce17fa129c78f04a51fee3c7821084e708ac3c7827281871e3c06142258f1e1b9c1158224895b1e3c11584ac895f1e3c11584ae84d708ac3c786e704d63b8a3fcc22b0f1e0a2a258c22b0f1e12c470d47f58f1e08ac24f42838f1e08ac141427b8f1e08ac13d42038f1e08ac10145e38016178a2e0c5090b810cde28483368b9314242e444a98a1212a2259c509096518967b186248c473d8c311429184920a42247c2491e7a123a3f9cf631ecd0c6e7b18f68848f091c18d8b6e8fe32dac22488df0f7e072438f8276808b06e402281be89c313845b547ed952a2a6c5c047eb839a1a0c48c8a5881eb03d45c980f28e17247c385454f960e153a3f4c0bb0395198e5b280410586198a3f3cec907ba3b2a3f1c477006e03ba3f0cb6d0d822b442ca47d99bfe0ae470047d590860bb23e8c3c9007a0e3a3e7c35106ae071a3e6c84316d111865b8847308c11f2e5a1869486772dbc239833a899b13345b8449196de3bc41ce849087732dac4218b6b0772236c60c88b28f871a0c2ad47b787be3e623dac22b0f1e0a0c1d8849f0a4e366a1e3c3c5078e2dfa3d7c0f1173a03d23d3c1530f4d1eb6020848507c11cf6304873c8f4f01042b981c288c72dc423984628f4b0f2c76947a383ca17141ad878c8f43169461184e88f3f192c13b473391b62104399479d83de2a1a3cdc939127a07223ccc64b16ea1e5e5a18b6a8f2b24ec546479396e20d5423b845c8f17124c20f45df953a2a42005c78f0bbe1e4c6cc87910f16002a3c9c25300151e463918d848f1f352c0aa8d4c8f1b3fe4138478b8422030a3c4c5271b0d1df60a981b88ceb2b9c52a446d83f219d216acb6316d21bec23684e90d760b52358c7250d62072a3bacb2915f51dce694811f1a4d1d263a48a5a8ee30cc42498426859b07243c282cc8dab1b545b446e38dc62dc209dc13b027214ca0b0c53b02c214ca3b2c49316da0d3c15487090d191d8e2c485548e1f2a743874009964a002237ec49316da2b2c37e475f9246297a3aec57516e51d6e19583008eb300e401842f785ee2d9a3abc91f03911d3e04980788e93068452a47478e921d1c5c0474d96e20d843a1c49308b502a605481ca8e832da459486bc8e7f23fc2d0473d8116168a107cdad041e36ba39dcdff112a380239cc5271b3609fa248cef91e1a3c821d7cb69055212441d747338e0213a2101cd0104050a4e042865e84570a4c021822a8e5b3a9c75e47279b5a20846d7403381e600cc077472596de0214218833a8e4736b41008dae88873c642218f1a8e3b2d940e5865f00761aca36fc6df16d91c6e7b98f828e33225c0e6470f96e62a942ba870f16c91c5e04182af0a19058e5b382230f0e058a38acdd51bb9168e0a9826087770eec2d147139bfe225c70043db9e320f6c78d4711824e072a387c15309f905d62d3817509d1002656480088e1b2a94544470b9202168228dc36306ba071a28cc51b0a31168e3af856682c7058c2d1470996da0d3c24b82ab0d6a2d8a375c8890dd51bf65b6834f092e13dc3608b628d7b2da444586bc8deb34a469386f1824a04ac0e546ed8ace0722375c88f17011ba67888f2480f301e42bf46e79cca0c5c73346e580a219e2371c4730681059e2a981670aad1b867bb8f871f311b7e4918ac30b09146628c8b7e8dbb22340e646db96e216445f383408db337746f946d78dde14e236ac88d0dfe169a369cb63140e2d8c38386c10a6505f61f1817d0aa11aa635481e88da32da43bd888b0b59060e0c181770b591b3e29a8c0b0a251a2e5b98a9d0d1518362fd853e888f1834223468b96e61a0c34546858d0a2da2366c8c50755) (q (ReplayFast.packedGroup 6 0x119201cc88b0db900c601c80308d93054c2fb84b6872b125c1ca426b88ee1b22112c9a31dbe25c411285b9137609aa3d1c9b90b921e8a338c67104ed274e0aa859e93a3382c6ea84ee939f2a7c3d98a88939b15d42bd481f8aea2a7c40f8b6493972c1c0458b6e8feb268c4b887f907621e443fa49c785622dfa0a3cb650082051a4e0cbe1070d051e5b28147037315cc0dc4687953a2a22251c8db105a1a1a1d3c02d009e0e9a02dc07300b621ca136c4a304d926f62b983868f9b187c3e68b7493773acc3178eb493732da47f08b331fc5218e6fc8862936f2dd45a1854a93570ae415a81ca93532dc41ac80c905e6124c23c8b6c91a3187c59988d0934b192c2c547c58f8a063c5b349a39b863714422cb6b108a2da24d0c34f08b525965ba89650b6113ee27f8bbb09f5267e02781ca84f725c413d499996e211dc4be46e19e4a1b824cbc85b1f0d264e3df852093232dcc5328550931b16a425a498b96e60c542fa84fe851f16ec147498996e629944144987857a0ff24c2c5f704cd260e5b8859317d61642310c4850c4126066948d270eaa1d4c5c0497f96e2126c06082f092fb2dc424d89798182164a4bac27b12e333ac0648cec92df22d476046e185221b824b6c0c10b2125ae3248b7092d324fc4a081c892cf2dcc54e855092cb2fd4222496189821b9a157c295055e0f1a4afcb710c9223b24adc1551075256638389da92af2b1454649558f8e159a464c15502a60f8a310cb6f062a1882235c46b1191127e21e89f1093d114e76484531d95229613a8e091c3d189676488a51d9501be1f9806f07f509d63128274896b189425a427d8c4a09f22fec6250bf90836312820c844b1894112426b8c4a09aa24fc49f03950c7e18f830092a712145b740cd95862a42026cb7108de117a018c0cd009a00c2149c3fb07ee0c3c14949518bd617c40ff4877959621da033c42700ce107a315c61f0c56152a4a4c229013a01da4a1cb7302a2147c27e478d9df23c4c30e82490c4e17040f2878d06b617142598f991f0e216c1488f250c7624de2828f048e2b383443185070e2924d63258b430b5d24ce3c28b68904f36b44138dae92633b244d38eca8da71b4c4748b62925f17cc0f348199f1e3e445388818925b00140e6492b80d203da494c08301f107b65b981ed0aba249e05284fe924b1c0c29948bf96d6210c48246f98d7222fa2dac6f90b6924865b6859700a60ed2419c7850acd1dd641987748a6f166c29b8a8e8af3111c2fa854a8aeb15d42bc8b73153e2d92312ce2d059638aa061c625018624746d140c3818636ea48ecdad1b5e366c5e38d9890333e3c40c8f908b37166c5618b6c922f19243714913888e2c1c1fb49118e961d440e649098e0e0582482cb6b11b21f0413b4299838e1b2c14c432186420c0247fc08501da01cc1fc48fd96ca231426e48fb890a010427348f98e3e1c840e448f796da014c24d83b483ff07fc0fd8b7e91eb0d641a048f39522306c54348f188de0c5402448ef9e223e1c792829110b523b65b88493118523ae6c384b916ca36dc6dc87231b3209fa461cb710696230a473cb2f0a91238e599861f14a923865b3815707ad235e5b386c1117d23561cb80599e423c8c2828f050b75015602c805516c523463c38ac514a923360458260919311d45bf48c388de119245fcb6711d2088a45ecdff056a380245dcb6f07f22e841fd48b991b609da373cb750bee14fa2f2c5e51bee37a218cc319082e192c5ba46238652124c20f448f8192162a18dc48f06350a16247862284eb09d4142425384a636ea312c0c31b790c6e18d8624851b0c6c7bc4287850e1b9c1468eb0916f0a1c75648b5850e3aaa2cdcac50b362d9a346c68d16d9226609788988eb700543ad48b3823a0fc418b85a08f871f0c5b9465d96de182432e4847888e211a42cc44710b11f563ea8b6a88db11b45b247a785861e9a385c9390e1522be5b884930696164a384c4930e1122ae2ae85730aea2d943d984828d9b1b345b548a9905a2da241bc8370dde194a34dc1890d350a7e14f8b728223047408848a5933a114c4d3849e903314c440c47338e662da225ec4bd065a121a355c6ab16d512e62ee84b88f431e845b445698ade15a45bf4545961a1512451cb7507ca14fa450cb0716e9153e5ba89af164e153a148cf370521227e36083d6913322645b9489d8aee079a44dc1c902ae1e0441787688eb719943ad48998d061db42cf47698ed2159a361c11103910b3626384c9038d044608a8109105e0b32087cb63021e2e6408842498492188a0cfc2830fea0ec43918d9880b301643618b6682b7056c0cf40f7810603da449cac309e91fce79083978fe63ccc1cb489186a61152446c88704ed01c6037807504c901a6034807104c9221e420883f03911ede010801f0de918c65b98f6d1ee63e2431885c103ca1e341ad85c50f6e12ca442c8db16c510465b584111107105c613858a9103241c2d0462f9d922fb4765428f8c5e0a3a43fcb6b0f5223642a344f78d8213da325c64b16e121f63e38a86854f2db449182a690f72d940e08b97037d21e63dd8ac5151d0916561824490ef055c54348758a32048c09483ee90e703440e5487184c201ac133486f96d237a42838df31c1109ee680827a8dc312cc18d86e090db0c4432f486b80820b0c07648698bf6) (ReplayFast.packedGroup 6 0x25b45b8494b949e2dd22f0c5e116e9245e5168b6a8c7b26b431e48cf922e2dc244cc133113122ce08d88b2894312845b7424782360474123482f8596233a3ddc359129515de4cc8b7083cf19040f342c58aee0b1236ecb0116d5081641787ba80531b745b84027804e0d3c0148204929302f44a4469f927a1a7a347c83f0f0a1a3a0acc15502b1093602a824c849f05541274b1d8f7e2c7218ec78506392aa6020847715512bce6948d2715e61bd258bc155162d221623986da907b03044428b00863b2da4383883c86030c74180410d85420432018c357006127b63c289ec96472d940c486548daf1c1436b4b21831612d60c481c6896312c425a499986962662018c18b006114c62988f8e963f25b45b84b1d91b220b413b4b1982aa098258bcb73153a243c1f14b138bee0b3429f49d796da248c4eb45a38bee168a587c2cd0d910ec61d884c28a6f15d429b456b837e2e4c2b5421184222792475c8eb13c926961e88c0d134927a676a89e8884f0d2c220410f8542043a02ec05d084d2c365b88b0b88de164a554c29507251d663e78758949b0cc45264571852a0e420dec3b1037a36ba27fcd291a4e2aa437a447b96e613fc5db84f8859f146c22041e78ae217bc23d82cf03cd2c164168b0391f222e241bc701106d2c062c78c210a552bfe5a1882495fb1a1435e81cc95f32ccc5948964837b361c0de8b648b5316a425a4af7953a255a57ac6b315e22c6c5b94af3800a2442578c6b3038205541f14aef8cbe06da0d0c919034229724bcc49712f104c609b8131026a1faa297c52f09fd25b624b896c8ef307ec3bc428d851a3e1a574c3f1150d16a628a85a88ed320bc3b44ae5859a121a571ce9f16da3ad41e58a2692e33b24765893112e12b8648f87e095b7185416c47ff9b0e2d945b38d9b0e462a9a317c9e90c5e1ffa56ccebd15552b5e56980c111092b5649d835908822db2569c0c904ed2b3e0648276813b125c04e41b996ca01040dc41a996ea187c12b41a183520682566c12710e906f61d8819f037a36b2564c03b03812b1e5b880cb07292afe5b884770d8e117255cc57515012ad60208477156a2ac233fce2304f908565b282150cfe283a55bcf8f14d23e4255ac6990f9d0b163208475058926160a98984956301045114aaf892e164a439c1ef151d0176033805d10e52ab66db89e48cef1f3c33b45e18bf617823adc75b038d2aae76989e89553076c488423b84761a0a553c27f07611496045852495430d642204a97844e08a40e34a53844e294a3a1c0c50e9d11063a18b7086b30d645b842159e323c6c50784410872085204ec09d083d2a065468c211521222e54e85df18422a32238c93b08e114c62988f908b031dfc533876d11161602131c263176a09924fbc57508a918961d88dde8a2b0ec4277449f9e323c6c221849e86b714541ad45b98b6e18942dc48e19d523af224fc9f7093d1e0e4a28b6707e21e0c4704a7f9e1a29c676989e91df11e963d289e892cf243c4b34a6f8aee2dfa536c9f5000a217a4e8c14d052909d613a8ddf1c3e37a44378df313a129ae78687f294af387c13a4a53845217540e38a5186520c02527c6150bda1112526c06705290b16162892e87230e445cb838e94972dcc2fb81530ae60b3425b45318a5e14c40e54a47843e107a238c471158630842ef4471958611c2522cb75059a1b9a22ec45d16e129067c78a691f2128f65b880c10f2513d65a184f48ef30b042bd47698f0a1da204bc097021d07a647c81c90d7607a2388c1210e211a2e3458b728ec31d843bc89548d172c6c3454775961a1dd251cc2c9091224ba519c84504ed202e5b985f7101528c60e487038e0620da516c8df09c2309420b4a2b921e2a7458d83e2945323e40b546c98d922dca415cb43164e20aa513c5b70b7128964808814944711dc1c44a21921a28b24ebc3f113ad287e5b18a070e0e14ea4dccb291371286e0a5813c8e7f245439f46a388ee1a8a2b3c7810acd13ee27d8b728b0724644ce858293fb30544fe47899b321e245b34a1990862daa3ddc7bb0f021da23c4c7f90f1118f6483863c942f12a43d14a1582aa04f21a9ca0d14060d4a509cb6b16861382508c0730395283e22181cb14173c6421e8f1a8f130ec43c4819e8f4b3ad45b68ea91d7a1e92504ca0b0a9127f6098813513e5208678c8f1b088620841ed49fb825e04cc4f949a796e604bc099876d0f8526465b9890d13211686483891f0b4106860d089a28e13269c38449f59bfe26ac70049f38d0629741d2891913e31dfc0e649ed966209124f5c77f074918363068b7493bb07540e643a38f0a0e8a4ecc9dd039926e64ec81c893472db414d8c050b0925c64ce81cc8b8b17141ad4395872a2dc23c6c9b90f19067e4d18971033d18c64dc8630845725c44d1822a8f6b268c4b887b48b733b7c2dc460f9dbe183a1cdcedf073509ce4b88272895b25c44d184ac895f25c44d184ae8ff325c43fc44b192e2268c258428392e20a0a101c97104050ec64d183b08bc7268c2f1400b9346002c6e88de683cb26e40f2435b93720d6a4f4cedf1dcd279e4d18dce93cb268c6e649e19dbe3ba2235cb7108d62dfc245846493bb2db448c868d180a0a6a1d6c3ad0a7527663c28a5493af2db450386bb0b2917a65ba85e90c2a16ba4eacb311246297236ec341175e)))) (q (q (ReplayFast.packedGroup 6 0xc7e5b78315076d0c0e181831e979f2dd454b860c942f3e547e68a16979b2dbc0458ab307e511ee189847a97930c5c464464796e2191c24c8464978f20e4584854a815301140544acd81a222ea45ccb6f062a197243ac30907e51dde5b58b4303de210c06488b883e3012c0f8412190ea2b3409083ee87771ddc1dd4bc39356053412f49d796da2b0c4eb4bc196de17ec1f94bbf882e309413b4bbd96ca0b0c0a98749178206da5ddc43107ed2ee6239897c8e8b2a7c0208b64823f14cc08f8744976f1b2c3f181c6843b182410e47398e7223aa17dcac305f52ed62438b72976726745b54bb196d21bac41683648e1b1ecc3864ab3888e17ec2a5475d95661d725d7ca9d08952eb6556852711d51f063e08b6a954f36645b38b651b0a149c5534bab8f662d921d0cac507412ea63248b70974f2b4452a432186060c825d1c7d902b903ce16580f2967f3c8c1cb481196ce072c32f809b1021233659f81ca88db0b0c466406b80d62e8a149c6690525023e0c6846c80f3023c03c498780de0352469cb6b1182234c2c74905920a2d9a42bc30f130d108e039806308450fd65b7885707e92e8e5b7807510ae2e8a39cc5dd16ce366c6d18738974b37745b48df90e292e8e03a806b07e90bce06482f288db157c2364ba1869e16425cfc31507f907a61f881e8973b0cc4033496792ce2dca5cccb650082086c35640938126071a3bcc77916c91e8e25987a2972f2d940fe803b15e1144e5b1868304761ad4289409d843e027204bcb63022e025a258cdeb096115ae2b58b64901b01f44064b9596c6344c3b987f88f4717243d185c5133a09e2344c91f0d11084e41684a30cce2d92107c0810afd05766d68daf04262d942938b67041e05724cfc6b30ffa267a5c8cb6d12762b0c5c7486790ce2dc23a4c74916c92e3e5b68923140e165247dc08b058623ea4c8cd0116c6344c3b988fe931321143554927917a2bca28fc1510a3e13e2406c15310190f3641a83cd0561243649384b68ed70ad412f4635810618d235bcb73121a262231fc4770d9622ba192c6b7064915861618b2487ab2dcc54f876a87a70e6c30843c98c7e1582157c3c307920aba15dc8db13210ac66ff8e01057627d415883d307a9264642086aa90cf1b2c1a0476b96e61dac5338454855f0acc15746f38de6219a3a9cd290ea6349a1a1cb730d06156c4c88342970f057c0c34207970e2da42948b8716862dd20aec207039504a60ae81588247048c09481ca8a8b2dd441c8544971b0e5c53f8f2097171b2c2c943c183960a5402583c094630a745184b89918a201a15bc8c507a10ace15b82b303951a6e113869a8e731ce43c88aac8a8f234c2a345ab8b4a16ac6138b6880ef08a403b4b8796e20d843248440970b221c557423b94c2298c11d426d8c3609b251cc2cb01dd0afe15f80f88ac3158451c473989722ab439c89e484df236c1374a1b832a089c0b68a1a970702bc0e3420980960f2410444678926119a5bec839118a18124cec64b16862dd2302c58b181a151a13eceb316da182c3028ec91d9624c4760899d116a217c704827c94bf1e144198a1d14bd2c3e5878b7296f713bc4ba87fe96f31b7442a836495b715d454046778cee071a2f6c5ed15b5296652e8c1514b10c765b48b3106392c9e45a8b2682f72dcc533817b08a91db6097876d10cd04ee5b188db02752dde020847701e10d961b28b6896bf26d44d981ef16bd2d8603881ca936f2dd44218b29136d2d7e5758a8696bb3404693819e96b7006c00c801d0e392d6676b860e96af263428388fe96ab2dd425d861f05b112b647f84ad16a913b62768e9e96ab141c4c6483b83f221ea37cc6f916cd060e5b282c31075058e5b38b690f0e058c27481830b592d4e1ae8a50830705bc0c14b5188ee00a25a7c3550d452d3609683da969311dc4574ad996da3ad41e58ad88efb125c145474985861df2369c4970182260a0c1ca5b0e92060c0e6427190be000c4fa41bd96c634440de41e583ca09c2228cb6716c61b045038b490da6114447c4b4b8e0214ca5a4c8df0f721a9447c8924968f0304369468d96da0aa434686b505552d1645b8ec0967f00ec0dd422384462d9a0d6c1ad0a652cf635286ec9673111c583853e84471a9411181c893fb0b2c59c42238d7e23641114815920e2052135c35504d5219e416803910cd0a262238b070a7d09e613c8288826327f40984b3996d620b446c852a966f187c12b486f90de295a488cd291222349a09dcb630e0e281c09d81e88a2318345fb833c8a17144428585b0966b2fdc29f4b338f9e0d02597c20304fd2c9e760889d9dae279a2f9c46f005112262f9848911392c96020847701dd2c162fd808b04c9278630f85b091ab16fc46a49c79e263c9247fcdd51bd212c2309c6130bda16ca157c2af055a0f1a41acdff1c020aec4e347619f1e29a47c8429396de121414946718192211433845ff91fe2dba2fec8350ec10a1e2fe8286841b08341434281841a17fa0f2c1e5050109e60f282788c1f27843074b0393c23bfa4f3c9e11df9094e12989e68187030c4f3427d9c4a09f24f2cdb913c92c065998b688a4b11cc29241a183422db23c1cac30f052abe5818b6a949f2c145b542cf859e2dc2519c7b3146528b616580f2910b22145b84999955e2dc2121c24316e1109e2138b7092db) (q (ReplayFast.packedGroup 6 0x9066cc827f1a0206f2118c97511d62dc45b280c1058608c41208b248463030470a8a571bd20b0c6ea8ddd1be638246ff82311649176e56888d68ba30d3c11e458392ea09fa210cbed16e10e3e320864516fd0d9e0078017152d0cfe1a88a9685930d9c1b48a9684f72dcc4858a6517f9016e02d8011185d044e100880880b7016c2e885db0baa08a42748113059a2dcc13d897511d509ee5b5864f04ea25d45b287ff0f7e2bdc5628b7109122ac202dc2c906b2175419f805b04f50cfe10882750ffe080c05a8d108593375470a8a571bd20d6432785d516ca0b245b8845b016a11dc688820311d637746f98e0915aa122c24a867d106909ee1ac85d516c602d65a88b7080b72dac2ea8ad516ca010454b8ac5098e2dcc05a8001002a0d6432785d10132361c19f88df11f209ec475827516e2116c16784770d460d3c5b6838f1a2234041f886c10b06067c2998d27122210840ed805a81a7361c5b280d316b9193e0598a97001a175404c8c2c847b2dc4327845a846f08f411b866095c32b845b64c319b462ab25a5cb6311f22d2c0e44c2f8452175404c8c2d96e21f3c23b886697fb2ff45b942759c2a09d226dcf8f07be136c5b94c2381461c043828b63094a107a5f6c51b16f915fe03f857e95d32db4010802318450fbe0108023003a2dcc2fa83ee81e303c405c8bec874b2dac58e820515961efc38f8ae882e705cc0c083a48da71b4c5b8499f81e2086c4cf4b8196d6236c36e4a779bee383253aca7514ee2e02182ca9d060930ae1bc8e9e985302cc29f4c2788aa2dba60fcb43183d277641389dc984b2d0c4e74c2389260fa260fc1ef17f530761ea81cc93ef2d942218a0b093e197c01f887b0af605544fb4c1b80aa0d6419884930b2e25ec1da4c199086152a60bc44713960fca60ac68314b1304e50e895485fb2a7c17e4c118fa20af21a2ca9f0689303e5b98b0712cd1f363e6862a86db0db45ba4c0b82aa158a604cb750c3e16c252fcb2914bd301e194867a93a72db449d868c860b1d142ba83048aa3274c41485510aea1982490cb6d065624824e0cb4316e905960b2858482eb2da446d870702e904ae09580ec860b27041c44301860a0c02601cb6d140e1b7a58bc575153e10222b8c26504d2111c58b439f829a15c2126c39f049929462ba8a9f0d010f0e1e18a50871315d43a2838898032dbc04585fb10e92ffe4b48bae97fb154460885628ed31f1c3b446cf8d9e2d8a504c30f0721239659688e51582282207dc0fb16e92fee1f88be487d32db41a583e883732d940a981b897f31efc5628a86913f227c5b34247923e091a152c5f50549196624280410cb107c65b381fd03e12fde1868b5297b30c1c1804bc38926119240dc5f7103514be5b983130a5d2eee5b785f50d6102165b7808517750a4e149857a973725d43ff4a51861e0e3a4f1c42d17860af24edc14b002e2a5c2fb88708c4318845b7426f96c6281c13749d9859a071c446c30b14a10a9630f82a48dff236444646bd97b22d921b6c61f06d913a654b84d504ad05be2d6816f09d10ebe37f89e313b507de5b686850d7a0ebc4ec41f596ce07d45cd81f697eb2dac3d988db056f20b415b4bf396ea19142d749dd8e4e27740ae4bf18f662daa5f7cac307e22a325f6c21b0a461a4a5dfcb71092e2c320c1cb65031a060a3d0cb6916021e1c3d040fb96122efa023c04701f52fae0648b7108e611725f4c1f9029e070a5f3ca351efd2a4e2ba8a9297cb2b0c54342a786960a9a3cecac30f392f161cb8b35873a3c82498c845107215aa3c6c0b307e51b8630e82490c4e3bbc5b7878d0b822aac0f289310b8a0f6c370463d928a18f223dcb75166a11121f7cb7309762dcc0e583ef08f52ee65618b6c92871e145b449339602187c49983a48f6b2c0430f8a5485a72d9c3608ad105a51cf65ba84cb0c9206a2376c11d022a0554376402780aa009c2ca456b85861cf221fcb65029e07e42b542f996ea0be421f478992ea1e22389c7b5033e2d9228fcb7312862f5c28f46c5826a04cc3b9891116c519463898b688837072435c86c484a7094c6d680c30ff6361c6c28bc51b5d0fae5b58b75168619420cecb6508360672125c04304950ede1f583b68427236c10941e983de07a21ddc115077518fe31f8b7096272c4c5ba476d826e1db259bcb3716e920f6064883c93af041c4eb4b7d97722dc2107c229041d2b6e5be8b6a8a3f147c5b942bb85762daa2f6c5ed16e909be1378b629437134c50d44898aca2b6a104c20916d90b2616484888daf26c436b433d867a2dd2288c51116e92f8e19e8b7493c327845ba45838b062db258ecb1d16d5184e3098b74944b26b4512482b935e20aa5dfcb750a9630fc2a14883977e2daa03cc0bd00f1023e0478b648dcb220c5b5436386c61b925d6c99d091d18163028b6a8e1726cc3854acf933a2b3a381c9b10e0513de5d6873887eb13dc5b6408981120fd22f9cb710c920d542f94bdf803a00640ae4bdd8046007c0ae413b827607225edc7ab08f92f66020865497ab01043304bd396ca2c8c34c81c697a32dbc187842d11752c662238b091396203a054c4fd015206fa017c3bf005e0ed2330c66116c921d643a8b6e96232c4458a8b80954f166c54747898f122a9a1f4c29505bb2db416e8b9b077d0d0e54f8342876f0c5c1f48b1907c5) (ReplayFast.packedGroup 6 0x26d44d98b6b0d422b5c31b847915d62bb45b484b1136626d45b586a109e22ea45b88ad70f2518de3c18b6c89e32dc45b58ad703a6120c31b847711b62d8c4cc84e592921f3a258cb6916e226cc5768aeb136a2dac3508aaf16c62b5c2788b7116c6125c4d98aeb136a2dac3508479175212c43f28a8908ee1392258c9b315da2bac4da8b6b0d4203342c5447995da2bac4da89b316ca254c5b6847917522dac3508b6917f62dac5b68ba90d42120c25887dd106512c65b580cd0b1511e64da89b312a62db45b884b106b21a8c23c8b630eee2da2258c9b513662d945b586a112a62db457584b116e2030427844b196c612c43bb8b6889631e4c5f244af895e12c24a9cb7116ca2bac3c180c116c603241dc8b688eab34a43aa8d26925311cc1a88041053124865b8836112fd242e04585fb101d22e650e875e91372dcc5b78315130d22564e58b190c9e071a407c227101d21f64b4870c9017132440544b196ae12c243ac5d706810a8e5b883550545203600a800d152e2032183c35912762df45b642a188da0b0c0a681cb05420c1a066c0c90f06033241ac61b03fd1e0e5a48b708a5f2ea43a640cd8f0614bc5b18b6d106a2d0c56180cd10961f1c43e8483135215d44d2856710662da2066c8350a5e2d8c3c1871f01922d0c5b68bfb0f662d943e283f1019a15d460f8b7110ea2d0c5b68bfb0f662d943e283f1019a15d460f84710e162dcc5b785f5087e11cc04287e105861c7243ac47710ea2d9402084770aea00041ab8bd290eb0b0c5cc48578e621cbc2ca483581922ea43c947838a5e2d8c38f8c0d01922d9c41a8b6d0d82215c5a18b670f062fe242bcba90f2520d65b88493069611dc2c9452f8a5e15dc5b647ff9686210c223857915fe26cc5b740ab81560f623f0c83516dd14be06487ff16861f845b38b71092e215c5b787ff15862da406488750ffe2b0c064852e90eb2dcc5838aff16be11dc272452f88ee14bc1ac89988a5f2d0c479866287df2dcc2fa83ef0a5e296242bc7ff16862b0c064884f11e623ec5b2484f86b22efa41ac42d109d208e5b8849708c116167bf8be7147e16123ffcba901921e4a02cc5bf00b1088e5b38ad104451f865b88bf906b211dc4cc47b186b210dc4cc4567859605543ee85668bb7176c5b347a18f662d0c56d4789862e243c13541418282057c26b813c8ef72dc4249828a8aa7010c02085528e773bc45b785bf166912d65b985f716ca1b240a9830d152e21c413080a9010212d20b2c1650b291a165b4882d11b61a12317c72316cd060656c862f155505e60bc818108a91cae3c38ba68e532ea426585e68b6f2aac4f489bb0b6d1bf604580a0870b0e145b746d1931a1ace5ef882714d91a6e5b78485117119f65b78385152d193e4a9887486ff17641ac844086fb0df41bf86608c0f2dd42fb8b548c0301f42b045fd96e600541858a4a8ba32cc44ac4599961211ea2aac3550c9215522b3cbd516c91516064827689d72d8c24b8ad7012d13961ac8592896f22545b443f596ea26bc2a243d19d6a2db41e5860a874b0c440e54385890a300211fcb6d092608fa1b3c68312650cfe08c8307807603e2177cb6d09362482164c1171251007600e885684eb2d9c6cc8527186109b65d2867e84830e141bf84b68467111c2fd89b681130af404481ca84631e24277422f96e63c6478d8443141e208c00189f68457055411741d78b3209b20cfcb7509a213aa0c3cd1316c61dcc115414f89a61a6a073c47310cd0396300860713763b02069c7b116c5017e4b585d080b7361c1188b631a22080c475827501ca2da41188d11040623ac13a87ff1b0e2d9468081bd04fe366402f805b06c62dc202dc05f06ce2a5c00a805b0a362dc202dc2311a22080c475827516d61ffc02f805b0f7e2d8c46f884501a503966ea8ddd1c2a2da46f48df314ae382439d88bd15e6340438940d396e21e7c220405b80be08c468882031b0e23ac13a87ff16ca016c5b58d01037a09fc6cc819f1a4e2d8c064871f0e422dc41b18a970002226c5b9814f01ca039c0698b52829f2dc41ae84930b25034e3db8b65060e1bd432f814f0d6619840eb84e50466061a02fc2311a22080c6c388eb04ea1ffc5b28b6b06ce034c68081bd04fe36640cf87bf16c6237c4228b6d0592192c1e88acf074a2c741658b7116e609040208b2508ee15cc02f86610f9e053c07842c9859203245b8847708ba0d5c19f42c996da08c4688820311d609d43ff8b630d822dac3df88df108a0b241ac8947128a10dc5b8845d107a116c1a78b4b10c2159a164cb6d0462344410188eb04ea1ffc6c38b6516d634040cf8d2916c6237c42282c916021e84368872b122224643f042c98462344410188eb04ea1ffc5b5805b163a2f2c49a424196da24ec56586c11a521b143df88df108a1c7c390872905de0fd4154877b101205e448f8b3c81a708c4688820311d609d43ff8d870482034c3248b7081a72da45b282311a22080c47582750ffe361c5b58b6316e20b24680819f0f6e034c3df8d291a4e1d443628b7108b60d3c5b2818d08822db456586c111be24ec17786fd05521dec4048201030217f40648beb08ba2dbc07280e70d661a2a2fec7bf0d822d940c688df023e27f4380891f0bfa07a4021896312ba1acc5fe40d396e22d940c6879308ee159402080d30d59))) (q (q (ReplayFast.packedGroup 6 0x65612386c8804f2b0c49c891f17520da40138678827b2da45948b65019a210c5a188db15fa0b1c25a40cb96e22ea45b180cb06aa0e52065cb6916522d8c5b888d70002032c0ca814116e613045b6891f0296286c113813d03d62b0c52a45f39e221874124414182822da22d0cea9097d05c65b186fb1652033446d83ad02e2169a12cc18d16ca06465b580cd0771050612c809d03222b7c5b888d716da247c39d8ac317520d545b7846f08ca135c0ca85fb044e05044348bd10b421ed4044831503d629442f9473b80021cea2f9ca1507c5096612c8b6a8b432dbc4348401117509665b685a1019a2dc45b68259123e17cc5b18933116609aa499cb6516860ee22d0cb6f128a168246bc8d716e124a60008ac691af235c5b18ba906aa1a8a46bcb6b16da2d9c56887bf11ae2da239dcb7106aa11dc484433596520cd202cc0590e7524265b8864910cd1f0646d89088b33111c2cc419983321f045b340b596e20d5405a468196ca06342b28680923b15942aa49178c3e2e72475c97107962db2472c3550cb10bbe5ac82ef0c1d171e2e3845a916f072c14a881484eb12e413a8d86902b11dc40a47cb8f962dc245acb2f0a29178e6cc85e28eef277428a43a5913a1ddc177c9bb1d7903c65de8b7281ab03c406a803d0749005e5b68017002a146c177404796c6046402348b187e223ca446cb430a5112e625c8aad13ca24742c1425d96d61efc48b425584aa09740774883859620042ba8af48e971d2c29d487792ca11f45b9486d888e2c24222486397e211f231cc82d0c7120c64ce864905f920be3df87b30cc62d9a412c1cd0d06288240ac03d0d251fd64c6815d0a291f961d886d709f91976239865c8f9b2ab43c881828f97124c1a58b0c8f7314543c884ee8f432e2c5b8443b960e027441244358cbe10d421d81fe8bc32dd430f85e0830b0614417479d8b06145227ecde90a2913e627e8bd709f119de5b580cd108609da06cc98b121a0362317c359086e00a2101c7bf04ed060e1018aad13ca247459740bf817e060c4ce8b71069611022f1c5df1b46279413a8d87165d149e2b886251b0e149c3178d8484db178c1364187801617742f284c50ced02fe0c380bf1b0e1fec2ee8e1500161794106867f098902fe0c1879d116202fc5b682811d3e26745618aa512761e4c546479d918a2dc423b8183133a2da44168b81163e2d8a139c5df04e51dde76c89e68e733b64581460f9db2183a39bced71605039645b80e48e6b22dc7614713916a039237fc8b51d851b5e7058a5684a7094c6f040c3818637822eec0c31bc5002e061800a89871c4c26144ef8e2613ba2b8c7131bbd12e64ba84b88a1b25d42ee4203840612e2044c08916dd0ade286857081cf039c5b84051856e2daa013c051004d1b3637f8b6a85af0b5c4ec44e989d22dd220dc8f9083505060ca814087132a741c44689978e2dd2329cb07182d0d261a4888c8bfb25845ba43bb823a0eea2dac9b10b69174e3d08b6a875b0eb45b144f7802217f2258c7011082194a234cb4111c9112e00789da875324fc512427f8212275a12cc9390d1108164d68814837b20c436b418792ea02fc5b68183133a0a0474f873911d61e4c552893b15962a0205fce1501922dc40608b631a22080c2ee80c316d237a405f882d11b6083433f83a90e721b3447541839a0209fc2258b69105a060c46287b30c09060e5b4818705023a7c3bb866316e606f446d818304b21efc44180c90ac22dc20decb1d040a2a7438f81bc88972d944628b69105a1ecc302427f9c2a25d42ee80c316c6344c1be877309ee12c45b4820d105a19fc2e9879d0e2618e46c341bd92d2112a0c3cd0112ea17740618b671b32368c27b84b11c2a2da4106882d0cfe18e42e98d87030e09fc0de8b67105a112446c87bf163a1c7c39b87350aee11a23d3c649169d1e766cd8b6716c6344c3b987f48eef366c129821109623854106867f1736174a38acb6d069608fa136c5e504d91bb649d87ca8cef19fc106426d84da0832140c281018625d42ee45df840617722e9cde31bbe218a2e7cb43099d0a0670a8281017d13165b48de90a0e29da258c00b1bc6179223cc57317d10ea66f18df70e290e8643687a686fb2d8c689877304e50b961298dd5001637842f240bf9bd22da400585f90bca141c6ea8de0815302fc054424183fe15ea04ec5df16c602745d48b4f16e102765b58777135e2dc42ef8b63092e2b9c5768aeb187a26d44d981ef0b9e0b944d989b5187a2bac57685df16c61ddc2e78aeb0eee26cc4da81ef0906177c5b184b108f22b9c5768b71135e03343ce8ac3183e0d644a381d30062162c1d080cd0b160b2c5b8803103a615d424b809d01822dc204ec4cd0b26175c2e38b6910660554330837d048219dc04e8a5e87430e8406589430bfa304c52d43a1859615d45b88497099a164c2eb85c712861bb452d89550cc2287412042e596ce21dc262835903a60b941d0832d019611dc2c943a1892e107c5b480a311b20ea2172c3a105ca291a2e7c1ef09062dc42e787cd0ba62da43ce8ac3183e0d644a381d3126620cc56389b9143a087c5da47778bbe2d8c2bb8b6c8d430b2c302463786ae24a2169cb670f720b4a2efcb6b136626d40f780cd15da2bac5b488db04ed0b4e5b388df05a513c656185de89632da45768aeb16e2) (ReplayFast.packedGroup 6 0x11cc5ad8bba8a232da45a186ff16de2d9428580cd16da2ca441c85790fc215cc5b18b7108e60304392884f0d5e10fc38e85111775140e5b98f6d07be11c44fd82850c4e3a7c7978ea705223af442d8f871f3212cc19b81e506b6129c7ca8f831ee60e5c248850315561a14475451185a20b7c023450b96d22d0c37f81f70c422dca281c8fb16c513765b28b6916861bfc2c48b708947273457841819d523af40c0448f8bee147a23fc8c10a8d0fee3d988391686231424784a30dfe044438f8b6f0ec611cc4578b6c87270d2c5b7847716ca15cc392843f062a2aa2149cb6f16ca0104149436b88ee0c2414c434396da165c38a42c196ca11dc0208573028e1b2c4cf428f9c0212dc6ff425580460084229412d825a04bc4754137826a04dc475401b8032006c229424d913a13b41d2424b96d200e45ba8b09136d03ee5ba883901f507de5ba8b290d11067e496815c80df2dbc778839d051d00e65b4803916ca23145b8836d00de2dc423b845d06a20d5c54b403980722dc41b1806f08820d7454b407f8d42256c1f1403980fe2dc45b4876916da2b0c0cf86b50d76162401c419f96de2dc42398b1f16c501fe5b68b690cea1da4561806f033e1ad435d807f0071067e5b88477163e2d8a09ccb43090501fe5b8861f044e08a412b87cf157d01be0fb824b00de2dc403f8b6d06961102037cb65118a1dbc54f87b302ce01bc5b48ac316ca1ecc46284dd02721dbc54f81670ed2095401c407f96d22b0c12586bb0d6a01fc3b4803916e2109c46d87690cea20b456186bb0d6a010458d85110c3e09340cf89e112ca0fc40e484d30d8e1a145408489120e247c616868306862a6c54a83931132268c3a785510b3e001423f865f0596200c36e870b0e5e2d045d842a59682239a01cc1310072236c416868506ca3054380875684ab2d9412a88c516e20db43c985ce84ab2d944628b7106da1ecc3b78a9f0aa611dc12a847a849b074441b809d033e27842698c2c84972dc423b8b1f16c5068e184838880df2d94462876f153e1ecc03781a311f901fe5b7807f090a092c35a8b1f16c5092e5b788ed16d9082e3e08b6280ff2dbc5b8807f16ca23145b4820b16d22dbc5b8807f16ca23141b6829684172a7c1b688850dc62db41ac8ac31501078e5ee8af2834704e4126824a80ff2dbc24281e316d220b45b78b710082121434288db0d0623b45b68ac30d760fec2cc82a500fe03345a185d31652084c1688afd0aa2001448c8317034617fc4d1865f06b221ec1c4872883c72c7c5b1407f96de2dc4242847b0a16067c60485f10bd6134c2818abf0d8e30b41ac86370b22082c03f84890582122c24a840316fe25441fc836b03c51ca60aa87c28d17010424283150cb22f844de40fd81fa21aa152c2a516dd16265b78485029e022c60086cb0ac114462c484cb0a2107de0fb847116da2dc41a5844086db20b441e41f78e5207dc35a8b630f4e2dc20fbcb710fde0db4394874d16d220b434288db0d162be4561893b03ed1fbe3d38b628e531d345b6436d86da2dc225acac313a90db625a8b6f08e60db45b4896d16c61aec35a868511b61a0c1fd44b58e9a2db21b6cb7106da2da430f8965054a19d45b7436d8c3e21b41b6883916861ca46078a3b09691ca65b7861f0e5217ec5b747298bce1ca4363888508e22db2288c18d12390db630f87ef0a220db45b747478e8e14ea1b6c96506da11ec5b98447111628d44b347ff96ca361439388b48fdf24ec60d8b6c87f72da44168ac30ed2275452c83fb0ead0e4e5b981cd15fa0e4c44c46f78b6e3be2122cda30f9903ee5a180fa827b281409e417792462b0c52e81770489155e2b887910c490d0e1a18b7287f704c401c836501461bdc3808c1513e62d8c10f8b01092e107a1c9cb0110d901be5b287ef0aad00fe5b98b6f0bea15cc18a846f07f601bc1a5890d052a036401f83928f6b2aac39c479786aa157233dc3510cf501be18a85f500dd1dd65a283ee874b3a9c1d24763958622c236fc47f0dbd1cee31283b08e17063c30246ff8cea14a2179c2f30b151b262638bf68d5f063c0c68be48cf322345ba4675968602743ba466d8c3e12ec2d743a58e6a0e921cacb710c920e5232ecabd15322a2a32acb750c3e132c2d7424d849a1aba1fdcb6f062a17d41fd461d940a27fc5d8455d86b20d2c5dc8a868a932d9432a866d038d142629e85750905137e3048b9e81a7237c069443b887614a225ac44d013a2bea1f7c3cb1139016602c8396869b14147828f0c8553022c28442598f6e0572123c7c7151101b60fe804b00d907b62628dd5174906565a18b750c3e24d20c8cea70dfd05c65ba8a970a2105060e481ef106504f65608b2d0a91032e32e8b6e804f2db448f88d716e205040658027128a2b0c4d18b69123e2dcc26083550aba04f404e88b315862ea459481710f2e09620b8c763069a137c1ee81ed0ffe2daa09ecb7316de17d4237889a804f2db45b8814116e6032c013870b16de2da40c88aeb048e1972013cb7116da1c2c5b78939019605045b984c111ae247c0008b650abe009c5b88ba9027a003c1b48928827b235c0a080cb16da24e448f8ac3134626544c78b6b0e162dbc5b984c116ca2b0c2af891f16d20fbc09e4027804e065454b8aed15ce2db456189a317520a9433a8a5d16d205dc154817116d5)) (q (ReplayFast.packedGroup 6 0x20f43c942ab96ea011c3248b7085272d8c3b98d13172a1ee213ecb7108b62b0c3b2427b8eee2632109cd111a020a0a09fcb710182208a03fc04716ca1594020813f16ea01fc5b7818d16d220b45b8879306aa20f422d82cb1002125424589510525079e023895f16dd04fe5ba80470c922dc203fcb71008e2d940c681e716e609ec125821316da15940208b1b027e0d5423b87891586226422d834f115201fc4e9868480ff0e2c13e82ab150629f4542807e84fb2d9402083dd03f206ea13dc04716ea19245b84213808e1d345ba80470c922dc20f3cb71008e2d940c6855f00821de45ba84c10c92079c2aa83550bd215f42c6846a827f04fc5b8419f9bd216a209fcb75008e1e9c5b14047808e04fc5b48b71118a0db43c141878e4e209c0cf414796e211d43208464827f011c1098b75027e192c5b8834b088104fe1708d111c2a361c3fd827d16d212e42ee84c50cfe061c46d882d16ca1c8c023821316ea3c140a38b731eda0f7c13d8e9f07961c4c5b88f2f06961e0c21380c906da1914320825d0cce0b446cd85830c4a21bc753873505de04fc74f8e1516ca1c8c6c38b691a0212e42c1862510de3a9c23b804116e61a146f48aab15b212fc2568d291a4e1edc3a886ad058221843418575184d04fe39b85f3018a11dc023834b16ca0d8c1098b75092601041e58f6d16e63f3c7d08f050e6e3c4431d829110b618c431483970f4612447cc8b1b1f0e3dfc30f8771122e1b1c21a813f1106293421f427b828e2dcc7b682e11a2238546c387fb04fa2da468084b90bba131433f81871bd22d94391804704263f3c7d08f05132611c454e8d9b1d6a0f4413d85830c4a21bc5a283cb16b22dc479783fb0f0613fc1b684ad1d521e9475e87391e22186431d82490522216c3188861072e28ac248414796d209f446d882d16ca011c0a3818f0a8a1e0a0a3c27d16d22d940238b7106c6084c5ba88db105a1e0c06480c505a2051a185c10902161f2452742e18aee011a0a3c14705ad09f65b18577008d08065ba86410bde19b2088c7bf15962a1a05fc7b315462cec544404796d2080408887b3118a084c5ba8b7116da2b0c416827d008e08041098b75017e2dc213ecb7308fa20c44a280510c5e2d8a05fc46f16da2da441688c502221ecc561883d0616192c5fa8b6307262a1a028c8f91701011e7778b6f16da2da44168201118a3cbc2868e1502221ecc1098b7516e22b0c6f48fcf1f423c146808477107a02fc185864b00a22fd443f82e108fe13ac16f88dd16c6344c1be8d9b1d3e011c4cc87730f9a1fe4298835906ae17742ab847d05f619742628df310de3dbc551867f04fa118c227839b1e22184479282490522216c31487a31f323e1c2528f7e86172db45618b69105a25b422f84cd16c60d3c46d860517020a9459d88f9091a247c42b8364840308045b88b6d05832d940208ac316d220b447d87ad0cc61a741618b6301922dcc46d8b7908e21da438083f109122c8c1b58ab484b7116c1a78b4a846f11dc1f742018402198c5b9420196e211dc5b4882d16da1da41008359128a0fc41f78b6311b623e43808b7884032db42388b6500822dc423b821316ea2b0c24482010c960b0c11b8b230d32198455a8c2d04b630a2110cb65008211dc2b9830b01722c8416042019c2a198c7b684a716da2b0c5408a9b16ca12247778d870ff612e40c385dd098a19fc2388e9f0e260e6c5b78b1b07be3cbc0208b7108ee1c8c5b4882d1d66084c7e78fa11e0a2a1c34a818f1b36160c312886f08c63a9c7888ebd05861af458b82210d3206ec3e78ab504022e641c583170b0203242cf83dd0dc2234c1a98584897b0d4418544a796da2b0c5b2848900822dc423b821316ea2d8c060803112da0d6c325855d06a2063c2a444a596ea12f454b860688c73acc5b68b45049904fe0e084a3027e0c5c5a981c680db0a5403681ca887f0c5c1c8430b808215cc1858a2287f70c8c57443ef92f22dc21c9cb710182213a1adcb710182266219bc35912761962179c8db1695084e5b483fb04262d0c37f8b6f066e2d8c25288390f6623145b8834b05e62eb43e543378f6620e45a188db0a8a2dc41a582998926118a109c83907262da41fd8b430dfe2dbc5b88b73161207dc0668213153a09ec14c88db16ca269c48884711d6a3cbc1ef8f6d073a3bc46c387fb1a0212e42ee84c50e4637a47d08f051c2a2c740c3867f1b36160c312886f01ca0e6c3088249168a0fbc7888f250522216c314833706962df219bcd11095a1e9424883971ee63e247cc84b3066e07941ad84a71f2a3e0c7bf83310c561e2c0518b7885332d8c1a58b7c84272dbc2398b6506c6124c41c8b43069601042bb8783084e171c1e18b63107a175c042865f04260b2c60384a303820a6418b813f182221221c9cb69168620e421f88db09ba2da45a186ff16ca0fec5b8818f07251376302867710ca26da0d6cbb1035a14d221fcb6916861bfc5b78b6511f62d8a1fdcb6916da10fc5b88ac3168623cc46286ff16de20e441e83fb109e2d8a21fcd870ff612e42ee84c516ca1c8c5b48b430dfe2dbc1ce8ef116da2b0c5948eb31f423c1470a81870cfe142c06684dd163a3dfc6cd85830c4a21bc0728b45049a0e6c78886111e4a140c5b48b430dfe2dbc28580cd16ca20e42b9851111b6084c5b882d1087e) (ReplayFast.packedGroup 6 0xaae33f826d055500c61d88791006102265e8808880a3014413a44b78efe2cc45338ac30ebd129e5b38d9b094d12ce782839d0dd1058e5b488d90f7e058a253c7230f3901be782806e893b1e1c568880882c72d9c5628162892324ec278448d8f922504544447f8b7e2f1223ac39d138d0bce1798b6288d712dc38c446994ce27aa22fcb6703fa012c0f9422584e20892227cdd51b0a37a42778b6916ca1b4447f43a18c921e7c543883f074105de3d98aa31676120a0a1caa5028504f60bb89ed07e204f2190c321038d0b1e5a1884b0f8e162a0d9cac3141a06ca0c3cd11030d0a0e5b583b9058e210c46d866710f5061e6ea8d85097237745b280310506061a21fc2af04c5061e45287d91baa1f944528651030d10d6786801b14e10fee4b48a88819f0ab406743f5809e06da0abc1570df10f765b9860909390cd66ea844314161fd414788bd104109367598b6d0cfe25bc126889d114a0a3c3f3418183023be2193cb6716d20cd45b38b690bb60c9c0ab43a190820fc21c9cf9907250e5e54f87ab151d0cd648f8ad106690e563f98b3f088616e42dd42f796ce1e1c56886c111d20bda13ac50d04e90e4e1548a1686fb3e3c29884d911e1025e5b18497012d0db60d081ca86d709cc0f24353932e0b467d082d0868f298c53083470a2503de3d780f710090bc617884b8868f1bec3a3430b9f4212ca12cc51504b21ee2182cb730bea205a178c79118610bbe11b81e485c33c340968a7080a3060c3c8805085a3096c7cc8279096608da160c62d05520ce47bf42a79ee60a9a155ceb316da182c27687128553216c31442a790b63e22152cf131e4d0a7e7888618852f3c44793400b801617e2145c00b0bc909f67e685c084e73f342e2425b9f9e1702125cfcf0b9108de7e785c4845b023429c4221888e2c1c44a4047808e2daa102c00d0eb107de12d8b70837b08dc5b841b391ba0a920d7c66d16e9034e0698b62835b0aa45b741a187f62db20bac80b16e5059e27c8b7282cb18e45b540318062130a0b0c79911e900e63ba8462806312e42b840278062009c01c8b7510561a6c5b9414395861e5209ec1650342073207dc04303d100c6018802716d220b446d870701f603245bc40fb804e03ec018878316d22cc4416831d11b61c0c5b6827f140e2b0c49183f1053a28c40b2873f15f904165b68ac311e500c65b18b7108ee030401c8105008200c416182c90c0213dc5b98a4b16420e82082cb6516c615dc5b68b711586041409e864b0c9223ca09ecb7116c611dc58f40fb80721a6c5b9405184e62ab2026cac50f7e2a3a01cc02716e22da44168b310ed2013458d80510e0611a446d870706ca223c444803906b225a41f88b6d0aee1e0c06280c906da0b2c46288c710a2088414f8afd041628043f6889080732da441680270e0e236c1b281f708d21c0c3b480fb16e20814121816711f207bc3cf8039035a0d1c23b834b05e101465b1810500a215dc5b14051809a07dc5b8802700a21e645b18b7108ee2c7a082c359086e0d6a028cb6d15862a0454d8243040a2da4598882d150e07bc0de8705115a041409e86d51762187436f404d804e050c5b4882d0e0e236c02680c916f10136013814316e22dbc026835900a211cc249859280a32da4416870711b60d943b48b6d128a2154028404d96d220b401381430e0e236c1b28b3102ea1a140fb846916e22dbc239804d02ce090c12580c101920db4463885310a21bac50081610a761a0c0e681b3035e246c116859d0d160c5c182855a849701343d68b6e84872a5455d8a80835b2da406080c906da231c0d6416788d22db45618a0715022a6c2464143809a2dc45b78b6301821eb209ac39b0c2d01360268b650f662a7c462876f02ce009c0a18b1b0ede23145b4882d166204d441281750aee2d8a0a1c04d16ca009c07d8b7116de050c1a58b7d16c62fd45b44143809a2dc45b784730db62d94462836d16d101365b281f716da1ecc47e8b71099e2b0c3cc847d028625141218b6d118a01341b68b6884872dbc5b48b1b16ca2a7c462876f0f66059c36181350dde1db441241f796e2009c0fb864901f507de0fb8207004e2da412581f704fa2db41218039054d09f65ba8b2b07e9090e3d38b7083ef2da45b88b6f03ee090c13e8b62848711cc49041f796e22dbc1258b69004e2db40fb8039051609bc064824285172da45b8824b0f4e07da125cb69105a2dc4013864d05160aac5b4828b16c62dc4326827d16e2009c5b4828b0c9a2db4125826f01920a5a155cb6f0a9e00e4153874d16d90a9e13780c90f250a2e5b88b69105a009c145854f01820e541aa8b7085172dc4326813f16dd09f65b8847311b60d8401386e308ca03241258346826b04d4379425b86962c2a121c46f04862e8415341e788de282203fc6c51031011e35284e0804f01fc15585d300fe2da413e8b73161226dc13e8b730582011c5b482ab11b60a2c03f81e70496009c5b88a3d06aa2d0c185876904b509f61608b6f16ca011c03f883916d20aac46d87410d0a0a2c5b888ed06aa239456a827d16d90b0603f8b6916861bfa155c07f16860aac5b7828b027e2d8a155cb690dfe01fa145c07f0516174c4ce804717522da40fb866316e50a2e5b1899d16d2011c03f8b71092e030414586ff16dd01fe5b4807f105a0aac462804716e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc46785910d4e100420185e7041e0f9211ec5c116c62da45b588db1086080c013830d15ba2c1c5b9823d0ad62d9406686aa861b02745b58aff16d108f65b98ba916e2039c0458473098217ec11482270d4e2a5c11e866b061a0ffc1fe45598ab20fda2e0cba914790da613d855c84072dac5b48b6711b2210c0668202841f031410740e7801e00441b480e68b77236413b45b991f224940e442a396e20314151440584ae11dc5ba85fb01162f3c33d8309080a0ff22dbcb7516de19f4306432f865e2dd228ec51d024203da08cc11910391036161818d081a233213dcdd504f508763b3821c865b2a7c196429789660a5a2cfcb4316d502ee48980bb0ca5163e14c8b6c80e32dbc2fd808b035a0fdc05d807102b903a65b7860304ca03a41fb4559817606b2283c507035911be5b785fb07ed02265b7846f17ba2f7c04443f5804e375468882450db20fd436b872303c514be36b88a5051e13ba294c68f05e5141e1fb803300e21fa2247c7070e3e210411680ee87d70d3c26643cf96c61bec3a5415188d62da2052cb73014a05440b343b1891e2dca128c25116e90ab65d282aa84a32ca460c423381d62daa0facb6b01d7026c5b38b4310861efc5b88ad706960a62067c2cb058616da04dc09b16c62dc424d80c103ed027e1618bab0761026e5a1809a813311cc04c878d0d95026e5b8834b1086033c5be8027011608cc46d85a9013e028404d80c90531026e2cf86ab16ca0534333844104be10242ec809b055a03ac0fa80ff05c60fac128865a819f2dc41b08473004e022c46d884316521dec3a6852f0192191c32183cf0d562d94206814d0ab214a455980cf07ed0f3e165858e813f027c28343cd9d3e0f2c140860a85630f341e782b08b6f21fc5b245a985960b0c1768b6485330a645b8459f96d62364101459d81862e9453b8ba31861033e067825e8b332dbc18680ca8a0f029c12f43f59a222d8c6ea8555114a1fe4147c28f124d04ae060883d114e04ac1d6432d96ca0b0c2ba87450cc10a2e25f82a48017002c14585071baa030a164c0c10591019e196806684072dac5a1820280772d94161803b07ea1eba095c03b025516365b58ad70f59162e3a98755130229d453989108a472d942af87488a23144445240b98aea1d1405c84cf0f5e0e2c5b285230cc116265b28b7f03fe15b40dd4523829a148a2c2c7c50d0d02ae2fb880c814b0294055458196de11cc0d64027804e2daa125c997049512a647083cb0f6909e61e584f08497092c38d827888a32d9c565863d08a109e625482788afb2dac013857d16d22d9c3df88d9105a2dc41a5847708822b3c457412f896604ba2becb6916d6009c5b38b6d0f7e155c5b18b710afa2ecc3cb81bc8afb2db45b48b6b004e155c5b18b7108ee25b2082cb6d07e204122bcc135138e09241488627132e096c2818279846e079613c8bb303c904be3968f05025d15c63df8a1289eb23841e58a70886b0d6421b845c87cf00f41f3838687b72d8c5b686c115a21a345708a28825f0b840978296869b22741a642979e0a3bbc5b786e9052e10d424f42ef9dde0e94170839b05dd0b8677783a50e5a3bbc5b786e9052e0b841ed4395965e15521a6c51f14e211d41ca42a59e0a0e745354231938e0d3415241e39a22361459787ff1a222d8c28a81e3046109ee19a8137171909561f884f4826f095409b854f04f5157677781811e1a04ca2adc8a50d6615520f0cac3026230720efc1df03c20ed22abcb670f7e176a21dcb430875155639d84fc8aa32b0c5988a8f150e251c1f885510281154e70a84fd89fa1b5a2a8c7851171153e12a801b13e910665b6849308320b720abcb67158a055a168c291051a0b422a4cf05073a13b41e584f08a4f1ba423a85050a4d0b0614882c082673bbc09943fb953a0fea1a9cf6d026a0d4a160c31b058113b67598b6d09d613c4276872c8a8f3acc5b688e10a6914466f486d8827b2db44918ac3166204f45b6435384920d4a1cac24905220e521dec3bd16cd0e5e562839686d72dcc7b683df05520a9c1b542c18a220b045b944d98b421bda160cf6f05810d26263834887af136449b84f686a71ba41488352872b265c154836a86173bbc0c08f0d052e0a44160813387ae04cc1ca42c1854e0b0412d830b03c90606759818086732dcc7b7833886d709f4281836a87af3bbc5b787f3169a0e56759839516d9044e08983d686730a9c160825b04f20c2e11b850306160ce47bf871a8a7714ec5b8435396e63db41ef83528a770d2c5e14539854e140a29ac7b509da131225fc4bf09da130a168c31b05a1144e3da8a710a2611d417745279de229c228fc39d09b112a67ca84a88a270e7409a43538c4e0d4a168c62d05a10bbe124829105dd142e5b38d9b0a151446146862d04b6079411b83df0a05142e39188fe85df265c154824b0a060bba178c011002a2b9213ac50d05e209d2122c5e30bbe0912185cf9b061512a67cd84a884973e6412545039f320c2a27ccf730c65096e7d0825a84fb3e8413e429f96b20a7a27bc60f053d0e6e1cd829e89e32d6430844eb8c1e184226ecb590c2d13663078616898b16dc39c44c38b6e3bea25fcaab1df50ec6165858a868f0d1c5b1416382c62d9a0a0c887028108c63dc8230840b003c10242c7858e2daa018c0511b361fe4293803116cd) (q (ReplayFast.packedGroup 6 0x15147bf8ba50cfe0f7c5b2818d127a1c8435d810b020e042479787c903d22e4456181310d52010c782885f0a46129c4528f6d131a2d14470854709ee0a5c12482910c4e092c0bf8473034e0bfc09f869900be2c040b589f282ff2dbc77781811e1a1fcc340849e81f72dcc07d85228053009c5b587210d76073c7978e150c92375474f835508ee0a8c1f282ed040e3acc2db8845044e2f2c54b805f16d237a411e845b0052236c137852d160234442e38405081e1004181816b1e0a177c7bf8eef090e3c640618b731eda0f7c0f08b690f7a1274255872b02d205fc1af41e19b361674122867f055a0f4c12486271efe3c146f48b691e5e385468083f50e5a0e94097829104961fcc7868a7108d223aa0d3c0130bf61924113837e804707845b9401d804600720abc10b020e055a0d2c1e504b609f2053c1a7034a029c287409b869a026c289448f9362123a24ac8db16d110362068b6481cf039c5b840bb892a02ec5ba427984f213b22f0c935138108ce1198b748a4f149c25942018136080227ac61b01362fca254c4c9013619ba1f1c4a90a8d093e27a81808017002c5b4417d87c605f412745d98bba25144a387b30d9a0d6423b8acb06b62d8c36088f90bb221e22eecacb11e5176646c872111f2221c3c0887f0fae20222ebc26d07a100c6680803085cb265c11bc62704b6140c0f2c23703c909ce6cd8b67004e0b92129cd9b16ce009c6ea8252846f09cc04d82368387026c0e18b750c921d322dbc09b0385035606a8b7481d703ac5ba42ed813616da125c09b049503ce5ba8b6b11b603cc17645a98b522dd22cfc59f16e9101604d84048ba72ca45ba4579813615e2177c09b05dd0b4604d82d08583026c160425b8136096a185c09b06150ce604d833886a7026c1a94327864e2dd22e7cc2516e917265a18b74894b026c252413982722dd20b8c09b02e1171e04d8654835f026c0d745c5813617822e0c09b10ed16ce4988b748b631bb45ba45af8b9e2dd2110c22116e9164604d86068ae3194c5ba4345868a2dd22a2c09b0e7911ee04d847a89d3026c2744543813617b229fc09b16250cf604d833c8a0f026c5f144d781362cda26ac09b0c25130604d8a448353026c0d4449b94322dd224ac9cb16e9111604d896484af026c12b441592262dd21dcc8bf16e90ede04d86e686ff026c451436990b22dd217fc09b0ce50b861dc8b7485b31f545ba400980122dd2163c09b04ad0aae04d85b28513026c222426b85fe2dd211ec09b0b5d084e4268b748407026c29f41ff81360b620fac84b16e9070e5b481f5040609ac18b8b750c922dac15182c3008215941e48b6d06aa11dc35185fd12961e4c2328b6316e6031c24a848b07ca16dc59c8557031a07fc0e181bb153e2322101c1f50afa375474f8eb316ea19241aa84771c2a2d946c287fb01861a8c39e85fd16c634447bf8b731eda060c1ef8ba505563cbc151879308ca19fc06383e5080a16dc2d88b391bd23bbc1ea8401082a1adc36c8f191e0a244468083d3042614bc124872d05c2189c1488369049507d60fa8b6516ea1924151835508ee02d41a084650192031c1f285b711462c4c2238b73121e2dcc1a78b6316da2dac5b488db1276224c0d9882916760d1a0facb7503ea2d9c1e4864905460d5423b85650082063416187930bfa252c23280c716e6125424583e50b6e243c54e828903fe23240e141f596da07d45ba8b6b0f7e19241aa84770d4627842d88b6316d22c0446f86c115a212741a084650bfa03241a78b7301a605ac0b489f283eb2dd4324835508ee135426b86cb08b904365ba884d136a150a06ac09b0cf22da2066cb6d034222da04fcb6911b61c042d3405385be236c5b1849b0182014c086409b96d6026c4218b688137026c2be409d8c8224ba04dc1f516e211dc11e8593013617dc066809d0cc6027c2498b6c813f2dc4101847710ea027c4958b6b1686173c32b88ab014a035211ecb7116d6026c04e86630f662d0c56b8b6883eb2dc45b582030136027433187b316860d641a58be516d903365b884770452089c2ec8b32813b2dc45b58b670f7e11dc5a180cd0f2e0b1c1ad8b6281372dc4101847716d62dcc04e8447160e272c5b78c0101362db42e78b65101e1b2c3d6409b96e602745838b7116de211c23b89cb17820c3c6008447013615dc5b18b7116de027c23b8b6b16861efc46f86050a8a28b40198073039607d45b4409b96ce2da45b8834b16de11dc5b5809b047a1ecc5b2880f09261e8211ecb7106962dbc04f847716d62d0c56b86e30bb208f204ecb6b1686027457d8b2916d10b1e2b88b6a813b027c5b88477013a2b7c5b7869b180216042fd808b07ee0b1c5b2804112161b2c07742c796e62dac1018a9f0b9e30941db837f16d9027e04f82c316c9027e5b58b43013e2dac16580cd058d027e260884d019a027a260c20316d613043d98b4317f513065b587b305962d0c5b6857716c618144218b688437086c05c443b8fa22db2186c0a116c108f65b7808b0a0d080e2e08b6316d22dac10180cd047a0c345b9440396c62da446d81c916961ccc35a89f0861b2d0c1dc8662847b2dac11e8b6f08762da211ecba916e2039c18680c507ca022c2fd823d08e60fdc1aa867d08b610042f343ff96c62da437d86910b4d0c365d48b7101ce022c2fd823d08e6) (ReplayFast.packedGroup 6 0x2dac065807916c611c4544888b139e2db41b180df061a2da442285cd152e236c00080af03de308c4f1836481bf166c5b380270006063404081f116d2055416f8563145e1a0c37d816f0b4a211444b826280f300bc5b7807d16ce009c2c084731216003401f8b6b00f211c44458b6d0b360d8c28d8b8311ed032e01f80b71766003454e87c5151102de0178b6f00fa2d9c01385810bf611cc04583f7121602dc06580b10166095c200845a81971a7454b407d96d601f43df800d007e11c457b8aa116d901f65d9803f16d6003454e804c808f00fc0178b6f001a2dac2388b6d153a1b240238b670f7e013457b8bb31541011e0138363152e15aa01fc047007e2ecc0138b6716d61efc290800c80c73bc45b784d90b4211d428f829103c901864778236808f00bc5b78b73121602ac2cc869d038d00fe0238b6d005e2dbc5b984730db6031406382cd007d011e5b98b69008e2d8c5b78473163d011e5b58557005e2dbc013856b0b321a7454b402f805e27045b5402f96d200bc5b98b6f16e2032c189808b06762dac2d982c3001a018c0178b7316de2dc4065831301160cec5b585b30c12054c1618b67004e097c03a865f00c2011c017857316e5011e0238b6b11b60b8433381be808f2d8c060804680c711cc5b585b10f7e2db456b80f5006608cc508406196de022c0178b7316e20cec16181530c122d9c013825f00ea2dac065831308e616cc00680c900c203245b78b730c12022c013825f0ba6236c01989ab0396169c0ed82330df61cc407d8b6c80c32d8c0238307067e15d45448a910f8a166c408404796ce00bc5b98b6f16e2032c189808b06760b0c0a98609004e097c03a865f16d611cc0068b63060e0cfc38681cb037e08cc3e28a8715862db2017cb7116d62dbc0458473005e10541288b68805f2dbc0068b6b08e60b0c020802f023a046c49f890317fe21f42c28b670cd2128c0dd83810ae100be5b5800d153a1234197804116de11cc161808b086210b401784730586022c18380c107de2ebc2c289cf080e0dbc06f402f96c600bc0e8811516de2dac0068a9d091a0cbc030808b0e3e1fc45b3865f008e05140e3864f088e09445b4404796d20a0c5ba402f839207bc0e9824709062a9c1ac894f00c62b545b680c90d96115c19480470c9e00bc1df8b67043a01f41bc8aee81bf10245b340878066284203ecb6f029a0af420a8bc91175018e1ac893b0b1d01865b7869d16e100b63df84e0802b048c3888588801b2dbc045848510d62dc4006884503162da42e9869b16e600545b6813902020b0c5b7808b090a01045b589c10b5e094455980bb06d2193c03981cb009e01f45db808710f500360c58b690ba615f409c810105862dbc04584850b3e0184006800f0022018c5b887cf0d9608140f3802d039601a424d8ab280c32da40308b7105862dbc04584850082031407740638586010407c80c716e101860c5859f0d362dcc110825116d500565b787cb16de062c0308b6b16e200542cf868b16e6031c110825116d100560308139002a004c2be82c316de022c242804116e20d2c06283c30afe03a43d080f900c6037c24c829503960864093806b8ada29ba030cb6f00d601845b8849303ed01ae09c82c316de022c035814516e207ac5db406b831604e44228b6b13822dbc5b8848500820d2c1e181010afa0b0c04581f9088e097c5b4806b0b1a072c3df87b301022d9a0fcc25116d107ae1a58b6f0116121418483f90fa20af209cc18b16de04e41198b6882732dbc47d810103162db40a682c3008204e40fc847910f62dcc2d78b6a82732dbc080818b16da2d8c0a682c316ce0c9c1ee881f16d61efc09c418b870a2dbc5b8857d12161b2c3d6410196e215f45b7810112160e1436587ac82032dbc08080c90f5904060c58b6702020ee45b4410183d62ecc08041eb93822daa0c5c1fd16de15f40c5869b16e62dac3e282c3029a07ac196813916da08cc5b441fd96de12145b881890586022c02081fd070a1b2c07741fd96de12145b882c3008201f40c48b710d362dcc5b587c516de121459087cf03461284184813908760af20f5cb6f011617ec33e80a083cf2dbc1878acd03cd068e0c4848516421f3c0d141018afa2dbc1c2890b185a08a405bcb6f0bf6080c2838101080207ac05b845a83d72dbc283840116e21b2c230410182022dc20f2c28505c907865b7808b0bf611cc2ac41a796e617dc16682aa831b07ac3fb845e82ff06e4331890482e7289c145855c80fb01f406280ee82171ecc1618b64817b11dc5b84081858607f45644079845201e405e80810bf615641504077818a01da080cb6f08e6022c23740fb9586274a05acb6316d2236c1ff871f05a900a60148b6b0c920f241aa8477054602d45b1845b06820d3c06380c907ca0b1c1768b010202081c2db8845152e2da400088db07fe151430a848b081e121c5b980fb0d1e0bcc35a802281f72d94161818d0082159412040b58c9202d2014c649005202d45b1405f8c9204fa014c10b020e04245b580290d3e2d940c680fb16d600a434f8b65031a24f435d810b020e0424324805f15a2237c3de841b008615143a68b690f0e127408981bb0a8214f422d82c7069e125c580817307b5017e0138b6b00521a7c1088dd5039e37a436c8b6911b638546c387fb018619243a682ad1d66))) (q (ReplayFast.packedGroup 6 0x1efc2bb8b7116d6210408d811516c62abc5d9834b088102c605980b116e22dac3df84770cc6176c5b18b1f037a2ecc1ac8110816702c45b282c316e22dac46c87bf0f0e2b145b9847108ee010406580b116ca2dc45b5804108ee23643df8787158a2ecc58f8b63113e037c5b88b6b16e611c423b8bb3163e2d8c36087bf0f0e2b1446c889f01622d9402080c9018a02cc5b88b6b11b21e1c3df8ac516e611dc5d98b1f16c61b04404800d06b2251c4a28a7908b605e41a780d305e605ac0b483670fd62afc16340b392ae122459186cb0f9e0e2422d838b01660d3c38481a9058e05ac05b40df88ba10d41ab835109122f4a065ca87151e1e5c4a3894506b6221c5b18ad30436227a05bcb01076502c65b88b6b0f7e02c41ac8947086e2514443835b16c61b040658bb302c2116c1a782f301be2ecc5b884a9016e1b2c10f82f0816f23442fb8b6b1766178426380b681bf0e8c5b940cb96e217645b540b196d61efc02585dd16e62ecc0588001123e02da058cb6b0f7e2b140588a8c816f23442548445045230b2058cb7116d617745d987bf11b21e1c562847701622dc423b8b6b0bba2ecc3df88d90f0e2b1408481070d7e20243ed841b163e2d8a058c887163e2d8c36088090fae1f4c295871f028102b62fd846c814f2d940a982c30bee15f40bf8477037201042b98845036e21c4053898480f301e45b540a18e26064439684c509d600aa04dcb65029a20ea04ccac306650226759872d1e0a05cc5b640878b722d8a03ec7b50a4d01ee5d9854d150d01c62568b6880c71df45b840619de22dbc1ce8134809f009c0b28b66801b003434d8b728057092403040259baa27d40cf400d804a00344e08b6a801b0094015800d16ca173c5b5402b96d22dbc0318b7108e624fc4a08071009e2db40158b67011600940068b650ba608cc135854b060e0fdc05d8b6316d61ecc0298ad70b52021c079407196de0034012806316d618242238b650b9e0d14038894f156628bc41440718b9e07d4109896880c700945b589c100c6111c1288b6880c73bc40278b6d07963a7c75a8e150056094c5b380271baa00346c28b65004a2dac2e7835916de12144be8d1103062e9433f896f113a1a6c7b68f2f13820f340318b6f090a00ac5b38027004a366c0068d8516ca2dac2e78359009e2db44be8d11165e060c5b88e151baa02242aa40638e5a147c538847500c62dbc242802b16ce009c045802507e60c3c6cd800d16ca2dac2e78359009e2db44be8d111e5e38547788b6908fe08cc57186f51a02113a031c29104920daa027c025001a2d942d78b6a805700345b28025153e2dac4e0804c804b2da45b5804f16e22dbc2398bb3001a2d9401588d900e2211403183ab011617ec2c0822707ee0094365809901620b1c2008464804b022c5b884730dc628e40588025152d01c65b5802b001a2d943d98a9f12ae2dbc0278b7108e62ecc1ac8465011617ec19e840107ed018e0278b7116de11cc5d9802b001a2d94064888502c22db45658bda809f00ac5b5800d16ca2a7c026404b958611f2015cb6f001a2d945b5802b0096133c5b68b7106960a62025cbb316e22214239816116da2b0c431402b96ce009c0158b6d16d22dc406380c516de17ec0458b6b001a2d942678bb3009625144a38887070a19f41768c2d107a0244403404b96d600345b28a9f15862a02015cb6f16e2124c0158bb3118500ae5b78063073a3c147788e1516ce009c6ea8253001a36145b880c11a22060c1368ba50cfe366c59781e10bf611cc042815d0aaa03941e98f2f009600ac1ef8f7f16d62d942678eb50072013c25986cb0522166418d8f6d05c9018e70a825316ce009c6ea800d1b0a2dc40608d1103062dbc04585fb08e60fdc2c0804b00560f7c7bf8b6b16ca018c5b88b6f011617ec23983f700962ecc205828880c7133c75a85d7009e1b2c059840b03fd013e1298b67004e37540068d8516e203046888183174a19fc6cd8b2f16c62dbc2398f2f01922da40e98b6f011637540068b650f663bc420882bb00e2206c43e85551eda3a7c5a2803900c5012e0068b6516d61ecc422822716d22dc456b86cb06ba2ecc220402b96d62dbc2fd800d16ca1ecc015884516d22dc456b86c7032900ae5b7802b08e62dc2015cb6b01922dbc2fd800d16ca1ecc23d8bb3005610445b4402b96ce009c0d68b6f011617ec1fb855908f62dac064800d01420984582830d09e600ac5b3804b1766165c5b7808b001a2d943d9803d00f60b7c07f80ad082e038c273804f03e60b8c0b6812905cd01ee5b483a701c61b92015c07b005605640ad819c80c700345b28ef116de1cb4031809b026e37a2006c00d16e101e63df85ba808f185441a403f8aea2a74078402f8f8a1ecc0e0400d801a01e45b7830716c62dac5b488db005e2dbc5b5800d00f2250449f803f153a011c03e8b67004e24ec5b680b716d2221c00183630bf60b0c045890b01962dbc051820f070a071a065c3650cfa098c130822b08d502de03e8b67001a01e449d8b6d06c62dbc017830716c602dc01385fb08e6022c1fb81e105862dac1868b69108a173454b88db019600bc03e8b67004e2dbc161808b0bf611cc4f183f681970d9405187070c4501e605b8bb3005e2dbc03e8b67004e160418b85fb08e6022c1fb81e10586011c006803f153a) (q (ReplayFast.packedGroup 6 0x1e006867916d1000e00680d5002e24fc000804d16ce009c003800316ca005c08d811d10fa2ecc213400796da2b0c2388a8116e62a9401f85f716ca00d45c9815301562a5c4388b21059a02a2001c017023604740268b67004a004c0078227013201345b38025044e003c00980170236047400184c1176621f43314003802e01345b38025004e051411382c3001a046c08e800312ce111c4388041000e0c8c32f802f07f62ecc2134007809a2d9c013802512160b0c0a28227002e00340018967088e0ea449f888b16e238541298dd510e2124c7828eef029e3dfc1ef847104862b047b68b1516d237a4797802b01022e9433f85d70db23ad404e8017127e222c5248a43122a065c00683a9009a2d9c013890b05860514113844704ce203c0468b7110e22b04121847103122404020858700e216ac051841f084a186c30a8439087a27bc32f8b11071a001c035409d910226fc78d83d3049208dc4cb82910dd200e445288bd07d102665b984c1176621f4331402b9d6a2d9c0138dd504a6366c00689f9138a00aa001cde9001a005c49f888b16e238547978a6514ce29a47b6859b08e23ad41ef804d16ce00940a78f7f004e242c7778189044e0b0c1d48f05023604746ea827304a602640268b670586000c041814500e20d2c0d082090cbe2e1c0e54003809a2d9c013800d056e0ae40a882b5000606840e540999c0229dc33f828707a2020436c88a500720e6c1248237132e0a4437488210136109c5d9887c8103366c13a402b8a023c6c53b82750cfe1b642eb88a507a600e4015407182a20ad4001836c804b005c000863e802f00942388b6d002e2ecc2134025804a01345b3866316e5009604e8017138230845d981d1004a12a4167814316d9009600b8bb316e611c42138b6c802f2da404c8b73092202745b8801716ca1ecc08a810716da0d2c5c281bd16c5005e04e809916e612440838115002e00945c28b68804b2db42bb8b62802f01c404e8b7101322dcc2488b6d009a2d9c1b180270e46003406f8e151d6a0f7c7b681d11baa094c6cd87b31b0e08445d2867f002e00945b4401796c6344c5978555002e3dfc5b18b670e460744013800d1e5e038c1248eef046e020442e4017802e053c0e3408180722d9c0138d9b046226441274025813a2dc4006809916e6037c70a804d16ce1c8c0138dd50f6608446c38d9b01d23444597855504a62e9433f87c500e2124475a83df1eda3cbc12480cb121605140a78eef01023dfc01c8237132e0a44118824f03420092065c8db013a1c0408388870f8a1ecc5b8809916e612445b6804d16ce0d8c01382c3001a037c4878a9d03a2071c0788eef01e623245cb80ad009a2d9c2fd8b6d03a22dc428d82cf05320d9407a80ca81e302645b9849116da02740e88b710a3601345b38363038e003406f8f6d00e23cbc1248e150e46009c6ea87b30422361c6cd80e91a222cbc2aa8253174a19fc2eb87c505863ad41ef803909260b3c19482dd0c8a1904078804d16ce009c04c8b7309222db404e81d116e2146c1b181c70652124c16e82b10e46003406f8e151d6a0f7c7b68dd50a0a03ec04e800d01322dcc2488b6d03a22dc428d81c7065201345b3849305ba037c7bf83750eb503ee2bc824f131a14546f440f181e20a4415481a50a06265c7bf861f149a0dec1bc87fc81f33c1450786e881eb175418040f39392270c25840f19e0a04bc3748c2b01360852074c09916e612442bb8b6c81c7242c2104071809a2d9c01387231c2a37546cd807101c61ecc6c382110b061552038cb691bd201345b380271baa094c6cd8e1500e219fc13a8ba480e302745b88e15020e221c04c8b7309223ad45b6804d04e62d9c10683d1168a11dc1e581a101d2003405b88e1008201345b382c30e46366c3d987c51b0e026c11786f509ba22747778d0107c2022c07e807081d32b5c3c140e3809a2d9c04e809916e638542488b6d020e04540138dd51b36038c0748b690db2221c36b8aaf1a020a4a074cd9b04e9038e6f58887155e15dc5b140df91420432069c3a5026902660268b670132198a065c0270c6a1ecc5b2865f135600bc06b825e81532d942ba8a9d0e1e02a45874099813a2da40838887022a1ecc04c8aaf16da15dc5b140b78f6a0f5a04ec04d16ce07bc04e80b715122a74552866316e502de5b8809d12762db44a081ef16d2221c56b87828167111c155409d97660272058c539034902be0a78f7e813b07bc0268b67013a109c331814316d902765b98471084e2db204ac72d14e200e42bc404d96d20034026867916d501360588b6d16e20d2c0268bb3088101365b587bf11b202c45b6857716c60274390841705961e1c56286b9101211244228157039e2dc41a580b70926013428b85750fae2d9404a80411562044c0e3857b015e077a04ec0b116da2dc423b8b6b11b21efc45780c9082e02cc06581c900022dc40588b6d08ee15dc5b18b6b0f7e2b145438193115e1b2c06385210ce201342ba80b70f0e0b2c4718095072e069a04acb7108ee14ec322809d0aee2d8c1a58b650d7a01040a2809503120e2c0db8543077a085c1e340cb96d602cc02685750f7e14842be8ac5150e02c45b6857716c61e1c08e883f02821eec302894d038a1f742b382eb030a0ef205bc0b116da2dc423b80c5115d02ce0588b6d16d6) (ReplayFast.packedGroup 6 0x1c2be85f701062dc423b801716ca008400f802b008600d41a080310b9a03dc02a878e808700ac5b88477068200ac003857d0bee24ac165804280572da446d80070afa17dc0418b7108ee005c5b287b30042006406480c7018a017429f83190c8a115c1658b8904ca0c3438b806901da00ac159837703ba15a202ec0c5000e031c16688db108a2a5c56782f108b6103c16340478bee01dc10184a9098e30b2021c01716ca1ecc5b488db00620c64064803480572da400380030bee020c5b8801716ca01740a58b71000e010c11485cd005630b2021c14b16e211dc00380470086131c2e5886680872da446d80070afa17dc0418b7108ee005c5b287b3076e1d0c5d9803100d224ac5db80ed01922b4c0008043057620fc0f4405d80aa0aac2718a230e8600dc1664055829605543d98845045208d45db8001098e0b1c5d98833155d011e5b8800716d2236c00b8b650f662db402382cb006a032406380c5063214fa023c14b000e15f42fb8b7106921b2c49540358f062db2018cbb3000e1ecc1658411134a1c7c41f876280570bc4207845a804b1c7c5f78b6d0696110200bcb71000e005c5b985f708ee00aa00bc0070afa020c5b88041058611dc1648b63007e005c5b68035108a011c018845716d2009407684230b7a01a2018c047009a2d9c7978030808f2dc40418560807f03242b0403596e2020c2b0803517663cbc018804d16cd00d6001857d16e2031c01a8eef00820b0c23b82c916c6005c7598b6d1c2a375468885df01863a7c221801f005a2d9c6cd872316d2091446d8ad7174a0ab4355882f0cfe361c7b68b2f0e76154c12680d3004a04bc142803f0c3e1b1c0a781a90d96115c033403f9eda3dfc1ef8237132e3cbc1484031800615f45b880c7006a3bbc0188b7108ee17dc015403180820b0c23b82c916c6005c5b68e151a22375474f872316d200bc01880251e0900c675985df018601346cd8245174a19fc4b782ad1efe2db422181d5003e00341a9824d113a1cec0968b2f0046361a017c6c709ad009602082c316e211dc164802516c5005e5b8834b00e2010416184770592020c010801f002e22bc06480470062011c2be8b7108ee22bc064801700820b0c1648083108a168c7b6802f00ca125403a81450d9600045b48887029200fc3674031805a2d9c5b488db15ae20bc7b6802f18361b3c37880ec805f011c001857d16e211dc45780c7006a3bbc79783cb1c2a375402082c3059234442ef80c30fb23a7c3db84431efe01341ef8d9b16d209140178ba51d6a175c33f809500622292023c0030afa2dc423b88af018e00d477780c909260d2c2328f2f002e01c41e58e151baa010416182c91a22177c06180831d3e0a04221801f00323c1448b8f7f009a0f7c5b38d9b0e462da412288db174a19fc38983d3008e2114420883f0b463db41248237132e0fc402a8290808f3c1422182811c2a177c0618d9b048a2e9433f871307a6007c00c879f0d5620bc6c38f6d165e092439d8553046e0e94023899680ab3ad459380f8808f03e4148401796e20d2c038808d000615f45b88363006a2da4391834b09260b1423b82c30082007c00b802f1586133c54384890f8a0e2c2bd8399078a011c02e40179dde2da446d834b092611dc1648d110106110c010801f1d6a3cbc45780c9002e245c2cb823f00aa1b3c37880ec802f3a7c14083cb0c160d2c70a857d1baa177c0618f7f009a0f7c6cd89cf048a361c0538ba5165e3db433f873b002d02360268b6680e32ecc220402f91b62dc402082c308ee020c0178707019201c40764035803e006448585fb0a4a0c24049803481030f2c2be87d91baa3a7c3da872d0a2101d612f8bcb04d101c608b8125075901ae46d800d0c7a23e450f406580ca01d430f8331092610a201fc0830042007c378886a806b01dc0e34025804a0b0c04180bd0082008400f88db01de032450f86f110d500be1a580bd0926164a015c57d0586020c0a9878f10d5009602082c316e211dc164401380262dc200bc5530129004e1ac804d16ce000c02082c3000e11dc1b181a116d2005c4228229002601345b38007002e000c1ac844103420d645b4801f00a60d8c0138a97000221143318a53062e1e0c0648ad70f921eec443894d04ee0ba43e38a7b02f9004e32f8013073e294c0178ad708cd005e0268b670006001c013866316e60d641298dd504222e9470a867f058a068424983df1eda361c75a83cd0796010416187231d3e366c00b801f0886020c3a18025062e00ac3228f2f0aee3444597873b09fa01ac24984771d6a0f341e580411d3e009c0fd803f07160b740d88331015a3dfc01a406b89462c84194830905ba3bbc157803f012a1c4417a8f7f03b20d0a012c007002e1d0c0268b67004e020c0018359058a11dc1618391156200940d88269055e19142204025800611dc0268b67004e0d645588391000e005c04183630586009401382c50926063c59081ab0a6e0ca45a9826910e20ed415785c303b2075a012c87b028a071c5a98025088100fe32282c5078e00942a140359dde0252015c3590881009616286450b8610fa00bc04d16ce000c00383590342197c01382c508ee010416184410f061914062801307220e7c15781c107b22c842e18b528027068432f8493062e128c590832907d2053416e83710cc1)))) (q (q (ReplayFast.packedGroup 6 0x740ae804d1b3636145978b650f6600ac0258b731bd2145426f843300d23acc7b782450e7638542ad839d0d7630141298ba50cfe3a7c1408f2f110e340403a801b12463c140508f91103228dc05a401b96c6017c0068069073a3dfc70a8b6b000615f46ea804d04a6366c6888245174a19fc56189a3003627b414e85d08057017c5b580031d3e38542be8dd5009a094c6cd8d11048a2e9433f800b011617ec2398b63001a3dfc0358b69003a05746c28b2f0e762d942ad8191180a0a043898f2f06b225144bd897312ee3acc7658d010e5a1ed405b807716e63dbc01e82491bd208dc28a899700ea00aa03bcb630366236c561868f02ee296447c834680d72d8c035807d00be2dac0018e9f1c2a15f46ea804d04a6366c6888245174a19fc0358d87165e2d9c5b287230aaa06443318b7307be3db40458f7f05021c4c56185fb1e5e11cc5b48077026200742a48271049208dc4cb8291096637a428a898d0b4214d203ecb6900be2b0c5b5804d16ce198c5b98a8116ca1224045803f008217ec005847311b6007432f81bb031e068c5438229018a2ecc1f5832480d73dfc02f8b6b00d60d644a2894700fa017c7bf806b06b22dac0018e9f050238542be8dd5009a094c6cd8d11048a2e9433f871316c62d9c561808b0bf63cbc005800d08e60cdc6c28b691bd22cbc36c855b003a34040c8815d04b201d42d08535007a01dc1eb84b305220c6c11b8997051a3dbc1528131097e13fc112407d96e6133c5d9845b069e14a45b4407796c6236c4a3894506b2015c4f68086807b11cc04584df085e17ec298837d007a23c440a881309ea15bc07040759a222d8c4c6828f089d01ae5b5805f0f663854001857d1baa01341298d9b1a2209145d2867f16c62b0c04585fb001611cc02580bf16e62da46f481b3073a00740ae806900d62e3c782807516d6017c3d9804b16c6000c5b98b6900d23acc04585fb08e600741ce804d1b363444122857d1baa37a436c83151ede38541298ba50cfe3a7c1408b6715863cbc005819b09fe09c468088a50ff209644c680a10a622ae41f340758b2a280c0328d85165e155428a801b131a09c44cd850080d7017c5b580031d3e38542be8dd5009a094c6cd8d11048a2e9433f87b300962d8c5b98b6900d23acc4b784730116137c215842f0bf600741ce8de90db23dbc140871316ce2b0c797800b1d96300c14d8f05123213c427f82710492340445287f904b21cb44c6807d0142022414884810a620ce41c7803d102501962be890b0cb202ac3e7401b9ede2dac02f8f2f1d3e0a043898eb312de3c1413c824916e60c5400584730142151c29886e900360f9c148808900ca0ce2034cb7300be2dac0018ac3001611cc213834b00ca01ec182405f80be2d8c32480e705fe2c040148b6715a22dac1698b690f0e1ccc1118001123e05c452a406780ce192426580e705da081c0344067804e022c035847700ea019c5d984ce80eb0d0436384d680d72d9448582c300d6031c3f1406b80d60314300406b838e19943cd406980522db2033c00b011617ec23b8b73062a12ec02184df0dc6164c06d86450c82019427d80d90242146401e82be80cb2ecc455405586b22ecc3248ac3150d014e11c823501dd010e5b880c7094a001a00fc7cf003d00ae5138291097e08c2012c5fb0df900860208575065a27441c5401f8cca0c8200cc7b302162d943e2809a802f04d449b829e8017001c5b8800b004a0082005ce150016000c74f828103aa003400b8b6500560f54475857d1baa01341298b7307be3dfc7b68d850886007c00c8f050086182c01284cf16da12e45d2867f12de020427880f9050a08dc4cb8f2f0521009600b8b65001600ac5b98b690d1e11dc54f87b303aa00345d98b1f0a762d8c5b688db004a008c0258bef0d6a0d6438089a10a65008602a800b009a2d9c5b4802b002e2d942be808316e61ecc010801f003217ec292830900a6005c5b2802b16e61a3c0ea8bb316822cec213813f16da2d8c25a823b00d5014e267879716da0a64249844100a618fc06481470c8a105c5198411100e2c1404882af08320aaa02aceef03aa003400b8b650056002c1ea88eb00063a7c14080430c16013470a84770afa37541298b7307be3dfc7b687b31b0a1edc22187971a0212e45d2867f1e5e0fbc0c38094808700ac5b9801716ca3ad475984cf069601c2005cb7100562dcc5208e150fb237a400b8d850ff62d940218bb316d2013c6ea80c314ee19fc02a8eb51a0212e436c88a5168a2db41a584770f661edc006800b092615dc2c98b631a221b1c33884ef131a0f8c1188065049d002e02a8b6d092601545b68f2f052238543ec8de9002e36143fd8b6500862ecc5b4804f1baa030c53b867f1d6a340425c86d9114a2d141a583cb00160a1c1e8847700563db43d987b7088615dc2c98b631a221b1c33884ef131a0f8c47084dd050a0aa40d28503054e1fcc0018e9f15c6130c2df80658b8a3bba02ac01716ca010c5d9802b099e2dca021cb710352134c36384d1185a08a43a7402b80562d8c0218b71176611dc58f4043808600ac5b1857716d9010e5b8801716ca2da4021802b16e22d8c0608096808717645b340359382003416d85d3089900ae5b8801716ca001c2be8b6900560d2c1ab835116da2a5c3a184c10f9e00c4225402b96d2) (q (ReplayFast.packedGroup 6 0x6942818997054e3dfc2ae814f005a34445978515066a26343f9854f14fd00b623b80c1006d00460118b65008211dc6c380310afa37545b68b6b1c2a0044007804c80232d9c0158d11018226644a4803d0f9e2c8c5618488800b00145d9801116c611dc58f401196da281c5b48b6b001e00145d9800d0052004423b800517662c7a008c45100920152002c00508ee2c7c0088b67005a2db45038b6b000a003c00680550093008c5b2847700821a64024401196d22dac002800f16da004421a8110805b2d8c0028477163d0016007800d0a0a008c5b2800516c6012c0e88d01005a3dfc0268b67029e11dc3e7835a805b008c007802d0cc601347b68b6d00363bbc018857d1baa38540118d870ff6030c15681ed0cfe2d94689802b08c62d8c3b98029001e3cbc28581810ec215e2025c00f001a00a45b6863d16d22dac0f78550806f13944cc402d96c62db40078b6b16ce00f40884005801e00340148b6d0c7a008c5b282c316d22dac005800501921c7c47c81ef03a6120c54e84770c022ddc3e785930172040c228400596d21c1c5b588db001e00340148b6d0c7a141470a80310afa37540118d870ff6030c0f6867f055a2d941618de90db2006c7778eb31e5e002c0028359086e24ec4a38e9f014e221c0208f6d0f3e00b434c87c70f8a07bc5b38b7b053a026c24786d7045a114c3b080c7025602540e58f7f005f053c00f400596d21c1c5b68a0716d6236c007800d005218f40118b65058604445b3802f0f8e1f240f78887053a16d4116800500462d940608560800b287c10584770082006407686f1000a12dc0e6402f96d62db4014800f16d21c1c50388db001a18f40118b65058609dc41f8841110e04ec35d80c1023e2dda011cb6d001e00a40118bb3099e2daa011cd010046003c02640239b362dac0078477163e344402b802f006e1ecc0148b6916da00343fc85831a52349c3628d850ea2010434c80490046000c02584a9097a1b2c21a40498352053c2688c2c805f014c70a80310afa375428680c303da19fc5b6801b1dde37a436c8b690ab6118c156800f00522dac797800d005e14147828761066a0e6c0c082311e1a0b4409980031d3d00be024800f16da2dac7828037140e003402f80c1005e015202fcb6b001e1ecc0148b6d086a012a024cb6d00363bbc018857d1baa385428680c3055a07b433f8de90db22da42ad8463026a003c5b58eb31e5e1ba402482d10fe63c340c0813714e21cb40018e9e80af2db401b82f716d1014e5b5800f0f6600a45b68f7f009606a4363843480931d8401440479bd237540f18074806f2d8c5b5800f0f6600a45b6803d009500c60078275009a366a014c02916d62dcc2be800f105e11dc5b68ac30bee002c0608b1f007a0d6c4a48bb3152601ec1a883570f9e2a5c0ba80a5062204640e5402996e62d8c0148b6916d6236c007882f009a2d9c331847716da211411482270f9e017422e8bb30f3e269438f81051156120c2b3883280532dac5b9800f105e01345b3866316da2b0c01b84c9098e1b2c0238b6300623dfc70a800f009a094c6cd8d11048a07b433f857d1baa0ab45b48b6b11b601247828b73000620bc5b3866308ee3a7c5b68ac31ede37a400d8eb31e5e002c5d9807b00a614243cb8945128e1c7c6808029110e07241fa83bb05dd014e32583a0808f10d42e084cd0826011a01bcb6300623dfc759800f16d6000c74f8e15009a094c6cd8d11048a07b433f896f0afa37546f486d9055a01247828b7316ce198c2fb8f6f16da006c7778f2f001600341db80a51766114c12680171a0209241fa830b0e5a04bc14882c1132e09ec11b807f0ff100c65b58b73001e01345b3866308ee17dc5b48b6d0976010c0d785910762080425284f5006200dc28e805302cd01265b9800f009a2d9c5b586630bee2da4006804900ae2dac5b9882f08ee2c7c1ad8bb30f2d015e5b188db00aa12ec2c88195108a262418e871f020901565b1827f16d22cc45b6892313da0a742e883af13be04f408d840280932dac5b9857d001e20bc0268b670cc611dc5b68ac30bee0d3c503805716c60d641a8835701822c7c4a4807b05f62a5c3e78575014a0aac0ba841d0622043a01ec0c10f6100ae5b38d9b0e460e52014c4db009214c2008c0c9168d003e324854516d6004400781c3108a13a4580816280231924014874d16d9003e1aa8477001e0044484401b811617ec5b5805f001611cc0018ac30afa006c060802b06b20d441ab8a97007a2dac015801b105e015409f403d96e62a0454f87450aea2d94150830f07fa03441c3402b837a006e5b5805f009a2d9c00d806706a20d5c0b88459152e0d64561808b08e612942e28b7300f62a04085874501dd006e5b1805f009a2d9c5b580031586022c2fd800b08e601ac60286bb0d6a2da446d801d003600fc032865f16e600ac4bb8c15079e21aa015cb63011600fc02081b311b601345b38ac309122a0454f832d153606ec0aa8347034629640e8891f0281006e5b5805f0016000c04585fb08e62d8c688806b16d200740ae86bb180a01346cd82450afa37545618e1516ca36143d98b2f0e76156c015804b16e601a418a84df086637a428a803d023a046c48f8bef1346006c3ae898d07ce27d201ec05f16d6000c2be8dd50016022c2fd847316c634447bf806b16d2) (ReplayFast.packedGroup 5 0xd2c038802316d6003c002857716c6236c06480111baa34440058e1500622d946c38041058a060c01e8013022a041c08d88410e022e1403c86670032366c01580170d8e13540a7802f0d9601b400a8021065612641d683e8802f38540088dd516d6003c00285771a22177c0618d8703062e9433f826d01ca002c23b834b00522d94023872316c6236c0168f6d1dde0f2c797800d1efe000c1ef83651d3e05ec0c883a515e6005c1248237132e0a4411884d91a0212ba017c0c5018e00ba010c0410de201b2009c00f16d6002c0028477069600440148b65007a011c70a8dd50aee34442ef80c31b0e060c5d2867f00463bbc1e5800d008600f45b28029000a0d2c23b8b6b001e002c009893b128a30ec0108872802738540088dd516d6003c00285771a22177c0618d8703062e9433f8b6500463bbc1e5800d1d6a175c026800300563a7c01c8b450e5a005c53880371efe1b1c30f80b30025010e0218eb50bae0124007800316d5012674f896f113a005c0268a89005607bc396800114e21b2c0578036808f2a740104043801e2dac5618a80807b003c0268b66806f00b47b6800f1e5e0924014800d04620a444cb8761046d00c600780431bd200c474f82811c2a2dac00780050aee2d8c68880111baa340401b867f0e2600b47b680291dde0f2c797800d009a0f7c1ea84cf1b363ad41fa803d1bd200c474f8281001e008c0648d0116d61ecc3728029153e00b47b68eef000a15dc68885df0022375406183cb1e5e003470a824507ea2e9433f871303220e9400b824907be133c17e8eb5146a1cb422a8a710fbe08c4023829115c60aa446a80b0807b3dfc01e82ee808701345b3403d926e025201bc5df01862e9453b828f00a100c65b5800f000500b60118b6b001e010c0088023005a031c06282cd16d6003c41780050aee2d8c5d9867100523bbc68885df1baa030c1e5834b1e5e002c0068e151efe01340018b671b363a7c3318245099e2e9475a85d70cfe25bc44e80171a0237a41fa872d14e208c416088d505ae0334571814b02be1a5c023402d96d22dac007882f018a031c002857716c60d2c02e853e8053008c00284770a76009e0078b6b0006031c0628b73059a00442fb882f000a15dc5b1834b08ee002c5d98671014a0a5445b869317b2037406b881b0d95008e3c18004802300141a58071000a15dc0138b6716c609740648782800b008c00780051eda198c0268b66800b003c026802316ca2d9c3918d9b16d6003c79780310afa375470a8d870ff6030c15680051e0a2db400d8eef03da19fc0088463073609240148de91d66003400183df1d3e1cb409782910552))) (q (q (ReplayFast.packedGroup 4 0x742d6809f0f0a006a016cb6b004a2da45b5800b003a0032015cb6f16d62da4005801d004a0032014cb7108e61b4c5b1836105321d340648bb30021009e5b480cf003a022c2558ab30ed5006e561801a8003000401a40078002001a012c0011381008e00080ea80430004128401f800202ea00ec0010ba5006e000825516e900660008678802f00041c9401580021722009c00105f1004600082e0801f000416c400980020022006c0010899002e16d800180022dc2002cb650cbe1032001c23108ea2dba000c001003600440028b6b001e002c0268b670f06124c00187b300322d941f4890b06521b2a001c0010036003c5b58005069601c40088577009a23b43c180270016022c2fd8477003a03245b38b630ce2004c0078b6b000a0d2c03880110aee2d8c00087830ce2000c476800d0192022c2fd8477003a0fb43e88495061a0b2c18c401387fa0c24365890b16ca2a7c5538b690412104401281ca80032da400f8023002621140638a97000200546cd8b6716d600142bb8b6311b603241a584770a7601c43cf8a3303de006402d8701002d007e0118013108a031c54b801516ce089c5b5800f000a15dc5b188db018a03241a584770016165c00f832b092614ec1e080190f3d00565b580050aee2d8c064834b0f7e01c42704013800a) (ReplayFast.packedGroup 3 0x45b180c100c500065b58025001e38542868b69009e3754061802b002a07b433f8de90db209b45b58b69002203245b8802b08e6013c04582cb006628b451c88cb007e36140008dd50e42006c68088db1e5e002c70a801d1bd22acc006802113062f34778831f07ee06d41a78103062e0c3c1c1837316e63db40398d11153e27d44d58e9f1d922adc0e5852f04be1c4c1d28023181601845b68eb304920024396858b14e213bc001898d0522289c02c82a7002e13e4037831d0025003e5b48b6b11b6003a00acb6b16e2002c25c82751b3636143d480150b19006e0168b6916d6002c000802b005218845b988db16da)) (q (ReplayFast.packedGroup 2 0x23c0138b6680131ac45b282c316e2002c01d804503322b5a002cb6916d6002c0038b6f16e200045b2858d16d60024000800716d62da40018b650aca0012004c7bf16cd0016005801d16e22dbc2398ab30042021400f8004800f2da400c8b6a8007001c5b5400196d600045b7801916d100065b5800716e2) (ReplayFast.packedGroup 1 0x16d60094001800116ca15f45b58b7116d2001c5b78473000a2dcc2af81530c1200240008b6502a60b0c5b48b6b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88404000000000000001000000000000000008420000460000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88404000000000000001000000000000000008420000460000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88404000000000000001000000000000000008420000460000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 54, 58, 77, 82, 87, 156, 218, 226, 231, 235] 0x88404000000000000001000000000000000008420000460000020000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
