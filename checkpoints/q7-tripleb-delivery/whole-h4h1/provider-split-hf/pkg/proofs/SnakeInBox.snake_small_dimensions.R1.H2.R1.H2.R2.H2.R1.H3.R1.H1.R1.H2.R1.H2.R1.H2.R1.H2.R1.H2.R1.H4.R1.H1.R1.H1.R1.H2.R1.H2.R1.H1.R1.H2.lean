import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6a054)) (.fork (leaf 0x19626c45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c43786d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd5da4246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b826)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb6565234)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121e3c272)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xce595242)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xe7dc838e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1e61ec39863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10e615266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12964b276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xca58d240)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2444788b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1288a0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba354668c5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1722dc1c837)) (.fork (leaf 0x110197) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1338b6)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xba56d236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125643484)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd1d9c336)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148860))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4781f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f23c)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d653278)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f725e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e22442)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c436851) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf15db256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a844)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1341680d)) (.fork (leaf 0x13625449883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1318b2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe9dcc252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758e3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdd5b3364)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4d88f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13c8c8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14620c11803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac668cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x117e2826c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b284))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbd5732e4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x132834)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3345688d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c436)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x73066)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x114621440)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x104a07) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf05d9256)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11b806)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122e3e272)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1bc35867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1298a2)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac738e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f19b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023c460881)) (.fork (leaf 0x14622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf85e925a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12a64d276)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xda1942682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11620c05803)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1308b0)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3946a8c5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142854))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x1b22644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126645274)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x107607262)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ee36270)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11161b434)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13d84a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf825e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb956b236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x124e42274)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd159b244)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x13625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xeadce252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c651278)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcd593242)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12222408809)) (.fork (leaf 0x11018f) (leaf 0x150870))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe75c738c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043c871) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d82a)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d80a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x128649276)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x108e0a264)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee5d53a8)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1398c2)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b897)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11361f26a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6604c)) (.fork (leaf 0x13623445883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x72064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a8a5)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10317b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12263d272)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21bc2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xced96242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff3fc)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x129822)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23542c855)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023f460881)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf7de825a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbfd782ee)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x129e4c276)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x130830)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc738af)) (.fork (leaf 0xf61d439833) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf3de0258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbbd702de)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11e635270)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d81f) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfb5ef3dc)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12de54278)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xff5f73ec)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11562326a)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3945686d)) (.fork (leaf 0x1021c434851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d85d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13a8c4)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105603262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea5cd252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11c63126e)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x121892)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x10d18f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x105147) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613424)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043e841) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbdd742e6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13b8c6)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee5d5254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x139842)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13583a)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c436869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1021f43d875) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf0dda256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12363f272)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x122814)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738e3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11b62f26e)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x11419b) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13c848)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1da1b43284d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcbd9031e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x101dfc260)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5388)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ce12422)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbcd722e2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x126e46274)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f637270)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc4087f)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c268)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13d8ca)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xee1cc1b833)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb9d6c236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643274)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04406)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12ce52278)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1322240c809)) (.fork (leaf 0x16224447889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x17627c4d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14426)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128e4a276)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10616f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda19416825)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12163b272)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2026a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x6704e)) (.fork (leaf 0x13623c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x130e5a27a)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0c4ad83c48a5723fc15c8959056d0ae615c88fe89630f94258452988d6241a13cc27904e60d6203ac0750a762402062c903073a0e9406283cf06cd149e47c88bb0c8d14961bf85850b01148e0a383bc8a43241c44a88828a3f23d42d085f68a3b0c2418283668a03068447a44ff8f321e6c1b244fd86ba11c227cc74909f113ee16e872d09f31d341b444f791f2124404181ec89eb16843cd858089271244249864a89e703e407d836689e323e424a808703d913be381870706c90b76480872905ba1cb2276c071019113ae2cf88f9092113a615f82c506cd139e6b28d7488af115c5e344e588ae2f12271c4571785138622b8bc089bf115c5df440188022b6a26ec40115b1136e2008ad689b3100456a44d588022b4a0a6c14d1599134e0a68aca89a3053456444cd829a2b1a265c14d1589102e2058aae8993102c55644c788162aaa25fc40b155112be2058aa6895b112452844a98892293a253c449149912962248a4a894710ec51744418882287a250c4411439110e2218a108897110c50744219402112c21089f28933112c4f7414f91da053a11fc23f0d7a240a244c08901d9121647f842708cb0954159445f8c06162c2f5409981320d6222dcbd917b6095e12b88fe88af2eec0018bbc88a72ac42c88ab288a3194c32a86570cb20da437c86fd1225113e1a48330888b067447a443f91fe011415c805501e110f6076802901e510b642b88f5009e23fa20ec07100d9103e3ce879f06c9102e551837f154905365608ac30297052c2d388f90299052e47a814a880f2ac44a08ab288032b3c1c98ad081ab035453d40df81be2a2c53d840701be111c2248a8b080229045288a6301be2a345358a74880f295449d8a56880329ec51b89331471037e22780df0892294c2238a45088a28d42208a25081e102c20e842d087a101c2008d731ae226d2200c4011385101e20389d0887b10f44ed442d885a27a220ec41d13f1102e2058a08881f10fc50b40df8892111c21d84410886299c5348a5514ae29445208a43146e28c450f8a1101be108420789f113e627b44f0820d13bd037e50080df13f5113e5358a788897112c4ee837513bd112e20789e08893291c1c18a48888f10ec2228a328877111c224843b0842103c5018a0513fa27c44f989ed13c208144ef44498886284a223c441144111162228443087e2852222c4411445110e50583811419110650c837d143510fe205843b140d102e20e840b13ed1076216841d13cd10b621e842d13b110f621e843f1ae235bc4d9443f8802270221ec407139d10ee205842113e9102e20e840b13c91076216841d13ad10b6216843b1ade35b44d8443b880226fa216c40713991086205840f13c5102e20e840b13a9107620e84211ada35ac4d74421880226f220ec4071395103e20589d3081e10746b48d671355107620089b8881f101c4e3440b8816103c6b58d691359103e20089ba88172724203c8ed1389100647489b687ef00244bb800a87d700244ba800a87cb00244b9800a874f00244b8800a873300244b3800a872f00244a9800a800b001449180068727001449080068707001448f80068703001448e80068007000448d800286ff000448c800286fb000448b800286eb000448a800286d323bc475890e86cf23b4474890c86cb23ac477890a86b323a4476890886af21ac00543558da2001a1a9c6cf000d0bc6366800685bb1b2c00342d78d92001a154c6a300050a9e3508002854b1a7c00142918b76001a13ec5b9000d09de2db800684df16d4003426d8b62001a135c5af000d09a62bf800284cf15f400142658ab2001a131c557000d09862aa800684bf154c003425d8a62000a12dc52d0005096629480028487149c00342298a4a001a113c523000d089629080068447147c003421f8a02000a10ec4ff0005083627e8002840b13ec00141f9800e13e400241e9800e13dc00241e3800e13d400241df800e13cc00241db800e13c400241d5800e13bc00241d1800613b400041cf800613ac00041cd800613a400041b78006139c00041958006139400041938006138c000419180121384005418f8012137c005418d8012136c005418980121364005418389a600220c0c4d1001105ce265800882e312bc004416f895a00220b0c4a90011057e253800882bb1294004415b889600220acc4490011055e223800882ab110c0044153888200220a4c357001104c61a98008825309bc002412784da0012091c26b000904861338004823f0994002411984c2001208bc25f0009042e12e800481d708a400040e3844e000206ec1610009031e0af8004818b057400240bb82b6001205cc159000902de0ab8004816b0554002409d82a6001204dc129000102660938000812f048c000409582420002049c11f0001024608c8000811f045c000408d813a001203bc09b000901ae04c800480cf025c0024063812a0012030c0930009017e048800480bb023c002405b811a001202cc06b0001015e031800480ab0184002405380ba001201fc05b000900de02c800480530154002402580a60012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa4e14988fc84e3001413843a5874a240a1cdc39b120521661d08902873f0e7c48143a38746240a429c39302c511361d3844c833f067c47a417f82fe23ca0bcc17911e501961c0806482eb05d4479417b82f623ca0bec17d11e521261bf858083e307c447c41f383e623e20f7c1ef11f108861cb822083eb07d447c42b5856a23fa14dc29b11f90a5e14b88fc8f6f1edc48147b98f72240a2f4c5e911e517ae2f588f28dcf1b9c47e45e58bca23ca3ddc7bb12051ba637488fc90870fac46d46ed8dda23f215dc2bb11fd0ace15988fe904b2214483481f9112241a40cc881120d19d633a88fa8c6718cc47b47b18f62240a3d9c887120d14ce44189068a170df429944c78cde23ea1edc3f709ad0f561ea83db122100f647c86550a7d00ee01e803b11fa142c47940a7898e029c54c8a91151e0404478444394aa02b452b40a78f6623c45358a6f088629540538a568c6f31e431b8c7a82ef05dc479481185060a2c1ac480b920e22e437c47ff8936051c20047fd816202bc1ac47fb86920cba3fcc213009203b23fbcb130c0e2c52298c53112050ade47f82b3056e092402a83668feb215c3f7c82f1332209a3d3c7a713fd11e623c8d388fdb11e469b47b38f662a123c1c783145506760ce8a3a8fd723e404482130eed1ca648086b70ee61ca2375c6eb11f91fa66898d1508691f9e218841f12211cc64808343069223f435b87308fcb30bc1638c308fc70e0c29c876d0ab91f6e5b2865b16cd1f4e63c874f18f51f3e30a81c506d21f3600283668f972e8410d8b9e8f832dcc5ba8b6516ce2d644a88b508f7f1d8c48946478c8e23e23dac32b12720cd23c5c6930cdd1b5612a83c6853b051c1e2429991fa024614e89270531023e048808f088906960d288f48d2f05140a188f90d1a23d2293c88f111a244a281c33112be0caa254c8ff04ea1b52253c74b0e8e244a251c8f101a2249c066444991f215342934405885e05a420244478db2141c374443b8b8a172c1b2421b91f6086c34b88f4881723d42d285f6880f176c2ee8364880310cc368430386ea140a16ac5d70b9e0d9204dc09b01d60d620a6c8f90b3a195432440df90721e2c37040d5860e0c0c48840d3985e0b5461840b3880e1ed4200814d08822afc20584a90946037c21d844708922a7c5478aa114aa29ac0698a55151e289c05988f081a728bc52180d514aa2a3c0698a3681ab294451f8a4f14ca29d406a8a868947128c52f84a6895329ac2548a751512037c55047b58bbe2ba2203cafd15f61ed4575840715d91ed62208abb09a61374264c5df15cd110626487b50f662a2422084a914ed1ed654e87b3150629ec54d8a91127a2a3a3d9c441094f29ac53944438842296a220c42109462982210c4a70f661ed422084430f4e10823dac78314591ece0ce8a3c8f4f27ec02889fc8f4b2eb41cb8bae8f472f9c0028be88f3323fc5fa828917ed15de3cc85771206342c4248d088f3323f43cc8577120634244258d0a8f3323cc68484191a1515de68484171a1511e623c8d350d9634ca23cc9030aee34d423c8d328aef15dc48347979aaa0fac6ab44ad9aba0fdc6af44a989462994256819d088e2902251c4a90f2e1e0c2514797833a28fa3c1ca2711ee28a403a88f08bbf2b7447d85df15bd1dde0f688f88eeb23dc449875d8b1e18ca0d0c1a10a3a04f40d581a4834323d40d780430a01067651b808b1471027647a819d013a06823abc907112622223a8c6b10de11d163b8876f12251ce623c886d08dd1cde001827b046608aa393c63911ed0f9e67683e719dd147e28f836487b333b41ec8cee8e3b240c3db89950f711c6e39389008e27071c488471191f207d40f6808106ce07fc0fd89108e1b02041b346fd98f231ec185876b12011be64838881133a22220fbc1f711f11b86414898d106111e623c86cb120511b623689068dab23fc2748367008a14aa369c907116e1e44440411985ea046417d44eb829613ac2d086d184aa0ef2367c7870f120d922f3c5e711e51b3647f804b05651b2e45088f68d9305140f646c7879e0f441b346c18dee1c041b446bd8e52240235dc7b312051a9667687f519dd1a8e3b3876d06d11a8641c86d71051105e20b884111f91a7e09985348bef17dc47a469992060f4409983a08cdb240c1e881330745198e12a88fe8c9f23c41c0803306d20344065892f05b9190e12683cf0c830f1c4a283c08c7f23e409f820103dd014602888fe805b00b447845779a6634d42bb8897120118de3ae875706d118c636b879d105118864a181a28c3f150c440461d8f2a1e4c1b24619856e23fa2f1cb191659175639889008aff0d742bf45bd8b3e191a2abc8a90aad0fb61f689108b7723d40d389450a0116e668e83a71a3d0c2e63c830b18f516de1b485b58d621cc22d9c93101e116c66288c648b5f32c41cc8cb28b5734fc2d5455b8ab635222d5c55b1a8d0bb617689008b5316f42d085248b4f22c445289128aff11dc237424184821aec481457d8b9220ba235c47708d50bb6175895705d915e667683d319dd15de699847f1a69156e6a183e51a8915662d286468a871c3c2a14557916a244a2aac25d06c9154e2e088328a871c341b241a7834e23d229fc64f11f114f645388b3122514d61d08957074514c635b88910f6514be47d85c90ce913ee27d89008a5b) (ReplayFast.packedGroup 6 0xa5c4aa829a936f240c3dd87b90d6616341b442f18f720bc435d49b58cfa172433c49b38a82195c4c3c53f130e192a4d8c7f10fe60da20fbc8f903ea24d40fb462191ea188428049af9202262c4b7807305d926b6118822a935700bc0558167005526a6129822a8aff15fc4834997920e12544408995839607241ac49938436131a4c5c1ab035e14724bbc16b098d19ce105867292eb0504435497386f20ddc1ac497182ea25240bb496f835606bc1b3478d91fa08ec20a82948d9711dc238447f8d9611fc481434f8abe142a147c34f0ee62402146c28d051e0d6235cc78d0f1e0d9211fc23f0d7223f24b3cc83190a0c2c6368c5518b9257e47d85bf0def19f433a42c78dee0b1c47e495b879a121c1e3495791e2217c49780ca92a7126c0a283bc928301cc06648db999a338a270ccc1193e138246ccc7d191922d662c8c6e9153316463548a1986a312222dc45b183d225e6048c1e8f33302461244a189421e623d2c7a50f3122265b58b7e910f2dac5c248678bbe2d52432cb3f16a9213659f8b5a8b7316e459644af895e2c2a3e7caf116151f2e2578b048f472bc458244df899a1f2c61b44cd88b61e8c610445b88b6128426684df17a1116e22d8c0a89431e5c25088b5172d1e5e34188a917011a0e33788a116d919be2ef889716ad177e2ef88891681177e2dc8887165d16e626a85df1635135625784d5160d12be26584af15e5168630681bd0f9d15de47d85d10d26158433745518b9a1e041bf85a10b1216021f5c68307d61dc4426889d11b513164338864889723642a84151898a0542210c42114fe112c3cb8a968997108426585b9150111e62bb8478917b22f423c48c98aee232249ec8bd119124ee6758cfa927333a467d493399d633e2498cce919f124a66638cd8924f331c66b4923992e1392490cc771911247e63a8c88923b31dc643491b98ea321a48ccc5118cd245e6298c64922b30ac620490f985a3102486cc2d1885242e26d8c1488af2e2c22b4909971a115a482cb6316ed23b65b08b7691d32d8c5bc48df966a2d2a46acb37169902ce0598b2691a702cc592442191a6108452e48d394b229c2256cd4d095913766a584ac89a735346a844c99a963542053c0a7161d12660538b0c8167029c0598b108883126457a40a791a6132426e84d3014e110455e48d389322be2465c49915ed12b66a784ac8ab735042ad44799a6211e2464cd2f08f11fb669687ec918b34ac3f645779a0e15da45ecd050aed1e9e68087a68f0733fc3c144e5994a1392271cca309c516be65085af194e32aa2d7c5af196d1f2e60e87a388b6301a26dcbd709b513665ea84d889a32f4c2684799979e133222dc4df0f321e8c5e6845b17b91e8e3d18bea8f331e645fc4457973a115a25fcb9b097d12965cc84a48f4b2e5425044df916a137c3d28b930f962e8a3d2c7a5176122d65be88a996d222865a98897967a22265958887962e177e58184d5895e2bba265ca95089512be3cb85df09aa132c55a8a93095d177e2ef8ae08f2f29f42dcca5914d906764f6819c89cf27ac0ce44ad89ce12b43cb8d5a895b12b46b144e789ce16e43cb8d588b7312b46b045778b72346c2bb8d108b7316e469247a78f4e34642bb8d0e8f4f16e469147838f06345c2bb8d0c8f0716e469044e589ca329c65744e58b5e32ea271c4e3194e32b2271c5af197113862708ca7195113862d78cb489b7136c270845b17c913863d18bf289b71e6460044d989b2136c22d8be289b71e8c5f844d98f322ffa268c4d109b2116c5f044d98f462fba268c79917f9133626684d108b62f7a268c7a317d913363cc8bfa88af115c26687cb175513363d28bb8897f139425f87cb175112fe3d28bb6894b138c25287cb174d12963d28bb48943138425087cb174912863d28bb28933126426d80a71572134224cc5df15c9112e22584d9099a12fc55b444b8bbe2b8a0cec4a5033a1e0c250844b09321e9a2c9c59311ed22163c788838b12212242ecc9d068a326a3a8c65311fa195c32c865506d21d143a846db8db60caa3dfcc7918f61bf43df473186821cc23cdc34112022244398469f891e1b5232fc82f0c7710d447f412b86fe0d84097812a80db0df4050808300d911ae23589068af7215c42e8663078d117e1be808700d9107648183d10d3d0ee61be841c876b117c47941ed91f20ed41dc81ec89eb0dfc27a41118c1a06f45488a8f0af61f3c08888f089af0bec4ad82fc885710ac1fbc3f70972135a17cc05d00ee0be231cc8f70c7625ec31c43a19206047c09383a082c70e4c1e8813d035604cc0b1455d8a720e0c32f87690ab916ce2d980f48a6b14d448145a98f3616a204fc383013d17fe2ff88f49103119c483446f88de241a326c64d11f1192632488f88c6b18d447b487b8c7623da325c64b11f117ee2fd88f490e717f447a45ed8bda23ca173c2e712011a9e00186a690e30f9446444cf87d6133a066c0cd11e119ce33988fa8ce319c447d477987061572397c72f12011cae3958900829f052c0a7422b800608aa2a7c08b11de153a396c72d12010e661cc87788de31bc447e46ef8dde23f21cec39d120521ae1bf812a85d30ba448042eb85d62402177c2ef120121861be806c90bf034447840c9819223c2065c0cb11e1033e06788f0852b0a5447e402b86ea00aa0d1c1a311e9))) (q (q (ReplayFast.packedGroup 6 0x4f40d581a288830e4c1b4419d94ea2584540411188a623c42218aff08822c2447a819d14d62c7458f8b13162a1e8c08884ca8b73114c57f88f1033a29ac3e588f50bc629842dc44e38fd221745018c29121a16c448d8923124e28246698cc509c6324c6418c7118c2313c52d8c3e954f114c58088f511e62bb40d9844116122c72552c7e910ba280c4ef4aa38fd2276a45ec7e911792a8642e892289c3280c42e84e08f071fa43c145af90ba16ba465c45311951e964f387a489a3279c26844d993ce1362485c9e71215126622984989403114c22044af9402114c25740a788a6029a266c45313ce280426644a19402279c22984a088b7280422989e708b5219e2298a0110cd19be2298a010cdd137e500845313ce137c6244a9f9402114c3e5479788a628043cb46839402114c3418b7e953b114c50085b889ab114c50084d49537114c50084ca8843114c50084208bbf114c50085df16b5237e05988de91ab02cc46a493d8fd224f223cc7e908f123263f488c88f4f1fa43d34929940624a254cca03124d2a5e42e84e289cb217464c84e4884b280c66142419406331211fc23f048224021fbc497084a085c1fb4a95828a21aa549c8fb0aee1a4c2e983650abe131a3c5c78b11f52a363e08a8b96722d0a32ec6610cba0da24c8c25505e9033e067892501991cae39589910e592a26384870b06c92a1e05280f2950b04841b34a83861e0c5c488407580ea23da40cc90711762062540c34106610bb6480834105d928be4808c57061628ba53fccf519ee1a9466e8ce094fb33b44028cee8587280422984d50bc616e43fb8b0085830b04161891094f3306c47f8c3d187e29de3f28c231806303253ac341066529ce501885d1996240c60d88ff181e308c61f8c4f18c231c46418c9309c633146698a6f199e330c2d78c8f18fe31b462e8c4d14e330e461d87e51806225a537c7e919ce28dc49d88c90f4e29b62ad8a69918a16ac53244e78d1e139a4c0c83f1301299e19a8331050202aa531c8391061234e33e88f68167114c4698a6715fe281c53180b294cf12640594a0783662baa501ccbd0f4232fa229cab114062ac45598a0708a623da503c13511e5280e481859315651fa63f488fe9403067447849e7940224044f38a0711f92176478885d140623f2532cd530959298e22080a69387270c480405b80ba016c0664a618fee2bb252fc25514bb109c1de4041920214e43b6871a805b0104016802a94b7306c6114805900e20141b44437886e10a441549bb945626ec1b34a5991721e444454a53886e10a441846bf849a0c1417f46a98d521afc3534a51952204045474a4f8d5a1aea526c25505fd27864f088f4939b273447c4a4b80962926017802a948f240c47e8369136e1acc1aa86f0948b241c45d87b2939f22ec24e82fe8a8323e42a089ce8aa720fc2a94a4390462062520c417120528fe11a8a3c93e31bac16b86e88b2b0d9416a859513e128f6128822a93d301ec4f44471890611cc2384a3b850a1ed24efcc6318e2277a301c2cb06cd0ed647986030b160ed44bc85ec80f301e44f44a398c060da251bccf50af106e658981b9162928d609e83d10a5928ce3fb8b010f4528c623e84ce945f31746368c7e89cf151c323442194d610820cec4e70076067217ccc0d184500fe06680c905f200fc1b34a2d819a00fc0644a2b920201cc18482ec83672c4c0d98b14945331e418d8c7a944f23cc1b3896f006605fa4b2c49b04aa0bd44b2830093e3103c4f8449f893e12443d94a25878225641e24a23999e33824fdc9fb11e928862f385e8943f2c4c30a8b14943b127424787b294372cec5a14a1991ea23e42cc887304ee14fa50bcc2f01a60a8c36383c6807b00f447c4a1591ea23e42cc864d04ee21ca509c79d090d1a8e63c86a318f509ae325826b0c8d284641f8828941f175413286bc807b166401e44878d561a9a1e6c487079a0f02506c28705020d62505cb130c1a2c52504ccdd0af224c46728cf513b5281e5e482411795281636383c29407326c1478c9c94032f2411f8bca93b30f344ec49ff8d6e1ef24fec8bb0a9a1124135864a93f7169442b840b044621ca4efc92112ce248c649892709c6277a4fcc08b05e927be32989ee8b6b1d9c2da459d91f219542ce49f78a6e0d924fac075019127ce424836493e30d942c1884893df196448949ed98c227ae6388c828bff090c11285fe93d301bc43049e7979208f45e5404d809a26aa4f2c1551221278e2f282270bd5260621d88288bcf26042f349e190ae102a4efc931198a276c4eeccd319ca33d24edc93d0f4e156c46284c90b5613724ecc3cb1221275e32b836893ab2d0c5ac49d391fa142441f89d18dd62644376450b8a6e142a4e7c6570c95273632b85450c9509be35d826f0f75272e28486eb0486179a282c5050605272647c85990caa19324e3c29104da19324e2c8fd107216de35b82298dd208a437844fb920213ec27c85390b6d270e27c83690d621cba451c409080911fe451847f1201098e31982630e4d26ce4d988f89383240444f8728815702a40558358847b08fc11e8900928707c44a181f2937f02a405589728b3b167432649bd906e20c20bfc8f302f224fc0bf49bb920208e418282ee937317442e683648b8f171c2e1836492ab0d841af83588f431e84483837a8537) (ReplayFast.packedGroup 6 0x3ec5cd4ba584aa126c0bc4ba3894a2dbc5c14ba197321b1c54d4b9f8a3a1afc17d807f06cd24a6097839c894b24a425247a592521e9225fc929097d2426494890888af24a422b44cd9252133222dc92908b5137e49484de8a6b240444a86bc848b240c1ac812f0489110622083668833210420c88fc848b240c4aa86c70a690126122822a805702c4024802a973b095434f80b707792e6e478803312ad22162cf888497330bfc03082f4922f123c24e881e904b241c44a870510491f066068c29172e2434627891718c2246c6388aa1190624c458687c115452e5e6148a78972b1e244414a6598ba31cc4908aa1126224f42ad8a650b5623143d38cf519ca2b5c5868a1b9906259c390c7d318d11c7e5b985910fb6286a132c2650e421c7c1a94b9387c20f8c1b347ab882e1eac3d0839c8c372c4c30d8b1497232dc459c886484fb278c13e85ea971f0ebc66e4603985e30c406986028bdb17b44bc85ea826b04d447b49c383be07a44e14b8d94ba109c5c5c0b7078d2e16105863280d701ac0f94b81884e197a5bfc67b0d1219d25becc2f0d8230c25b0c8ff08662d825bcc5a310910fce31d83f3105d2dde0a5859f0b4623d421983bc96eb10cc47f45238866148a590c47f08ee207a20cc4170832240c41d88f28e5f1ac43af872e92532e441058b8e814f24a4053894d1611029e0538b20929b2c4c58a8b01129a2bfa5b6c6b913e50cde19b834706762442276c8f106b202ac2764247848e08aa5b5c8f30cfa248a291c4910a452b6e56d83b88e87022c12b874305e92da62af856106c92d8e47f8b61809e0aca0d6c1b1035a24425adc78511152d5e0a283c0931320c44c4882696ab1004219825512d325a41df4b5395da1f3c4798b1d163e06cc57f87a296971cb43958345868a23f25a0c8f505aa17da59fccf119c2333c59ec425166f31fc64087d318d222a24a8c42d08891c5e38b86ba920b1a3c263437b891e0dec20048e9920a23a45b28b6716ba2d444a88b4e965f240c44986ba9647093c17a4a998abe158420749e7815a19c2272cc2f18621f9437f88fc8483139412044d189ca2a62252c4a509a1126624c8b209253029c5914241848224a226dc24119a9136626c89e709b6305a583c4d918252a5e26c8c108d0b325454b420b8d0a082c478468591e61a1447b4af78d9e2c1a574c1cf15d1154e42b87910aa528fe1408a3e94971c1457b40a38146292a21ac85711fe095421a83bc965b09d419949fd93fa23e2595c35f147d284e36b8a12869f14dc1a74aef888e23f214ec49105390f7e0248aee8123024447e423186ee08c21eccced19de0f641ef472b8e562402273c4e711f11cde1af82530e6d170e2c285c310910a6e14d88fc8f9f232c3e74941928223c2593c07d01e52c9644a87b296370dc41b98358963308ac1ac4b179122241a588c6b7113e1cca587c6b711f92c366498a969617241c3cf8520960f0d9416a859f11052c16481841107960e92581c9070e0a22545224af98e0a2be257ec705120d2bee3c88906913b012c07a4843913a210a57cc40f15ef225411f4af586d60db41ac40ad815a23c2495c0f3125603d2550caa115312bbe05181671491236646c8aef12212bce26a8a9d0bc606cc57f45af98fe10962128c8f0b5d2a4658981bb1629250e4a188f89473181451c4a8f8d1e19e213ec27d06d104165488105151d2bc64818cc9199e339c49d893d0ab629942d588c514fe1e9a577cc2f05a630c2574c6cf0d5e1a9a46ccc31185e0b3c47f42d385a623fa270c8d909c12b9e02780f495cb23ec2df8ae38d1a19d2570c04f11e9261632589850c9111fe23f88f695bf0f4409f8a24819f033c478428990ae0b544134115851223fa087c9d9021e04543634add82460d9a4f8c8f9169e1f6c4eecb5916dd114e4788a6b08a51f0612089dc8cbb164c4b745ff90a2216c2534231846209cc51e43d581fa03fc1ea84f28b232dd43e08b4f16b10fb637589f10bfe0da21efc3df12210f9e6768cef07ce0fb20e1cb650cba2d9a0dfc1bf0386244209ac1350b2223ca56dc0a101460d6256ccc8319ea324c6728a9715af090466948458cfe21144214ad5828a289249bc429078924be480823905d103be076893701dd08fe45d888a847b08f411f88fc85d32404177892f05d12b360db8193159a23ea569c68f0c8d2b4604482fa959f01142d9407580ea23c2566c67d0b8e19c2565c89511152b2645c888a958f011407a4ac582860ef2048c12102460242561c6c30d4d2b06449888a8d8b1b0c3624abf91ea068c49581a48d8b1b141de4ab784361a3455b4abd9072291a55bcab711f12aee09881591221293e48183650d72293a55ccab311f52ade0448776956b084c2224aaf8efa2aba559c68d12bd1a06478867d0d0223cc01980ca956323cc09a817a8b2703c402e80ec826b04d42c989028aab071421e811906cd0aa610f82a90aa92abe45b854311152ab607985b300fa01143634aab8ba623d21a9c6f104520d4a554c8fd0d6e20e437889c506a70d4c1b441c581f201fc07940638192018c06541bd96262c540de81c506cd05e604482f4817305dc05c81789537052c2d283c094d303f407f8910924f04a41b3492391e6163c41d85e48f97021c1dc44cb99ba24c449e855b19ca33d43d38a6888a7294454d444391ea)) (q (ReplayFast.packedGroup 6 0x1a6414fc4e9053d342612683669a0f03a417a4d05965224fa4eec5e3000a27740de4d039206332c2bc8c5a927f240c1d2893f073d1db629c876d0e5505d65d5813502e9340650687b497a7101c2a344cf882611d41a38209099d24163c988f50b4a0d3c4eb861c856305945e9416f892a240c052808902f22b4408c82b10b6603f407f84f3026605840a98a69165205bc1cf454796d224121a7c547069d121e2ed84071766121a67fc61d0fdd33ee225854e96830d9410e8b4099f326cc2ce836899e722544834ceb8726180a674c7db16a1338e66b87a498272d945b382011825311e0b28c4697a3084c076409b920e2f444cb81cb01353386044821301dd33565a88b6f172233540e1420396ca2d9c0e1820304021f3266fcb0d15ae29ba396c62d0c5e1cb266dc4db19c93366097835899af3254444466f98ee19ba66aca1f0bc5334e57688f311ea2c040d98ca2805f00bc4784cd1893623fc56f8c7d8112126c47f825516462ec43fe804b050e31f42d94ccd9846329a663c0ad098d331631d878519871fbc660c5d3195932fe367883086330c4418c8910997b0cec0dfc033037e05d265dc113021d32e61c98366996f103c65ac2d50fdd32ce1d583a907a23192658c419106132be5c384be888333b45c98cee86370c6c2204c9b8626326a656cb7511e932ae20386cf105d32a65cc805780ae2b7258ecb1d1661268e41589a3104d0bde03f831b05ed329e61c8c00994b084c2444ca38f46178a650c1150f69327e12d8646993b00ec01c86e899370c344884271857e09c264cc08505e90fbe1f78cee992f178c5a247ab8fde1eac4154c958bc62192272cc2f1862139437d8912992710644154c9198f231ec514844097db2fb448347ed8f0616ae3f685aa991f303c61144418eda110228fc8f505aa147a0f8cbf103e132364328bc4991330e46008c5c859730bc1658c30990f29c460045a78b4e222a640c6b7175931f615c8be705ed31de5898b15037a0e0c3064c75810e0d6262dcc6918c6316a637cc6d0b5d1c3617f82fb04921c32635cb830949319e2f18b4516b1319617f8b99124d316e638892112ce31665508c53961a24c456b8ce519ea29b63d38a6c98a30d64115c24f0455298e241816f05fd1e5e3bd8a6287e31e5c3d240af815e021407643ef87de0fc41b34bf999da2fe46774b3598be31b459b8b3518fd312e2d18882989301fc4954c2b8d6e20e46154597842203c22c1c5830b2e2eaa623c1c917a5296644a8a5884cb0d0c41c889f13821cc429b8bb304c9310e5b4878a98830d942a4c549069d30de35b8839113e1aea22dc45b09be228461ac7e5180530ce4bd84fa985b1e4445b8aca985716343de4c25912e2282610c6ab1585307e3a6872a8d6b1ad43de475d91ee227c3ae4bdb96ca2f6c5b34c1d91f6172433848498b3e212260bc6b70e35302e57f8c0b11e930562e7859f1729302e54f8c0a98272f6c1b34c1180ee0d9a18acc79062a31ea605c5e314c22952538cc1b11fe303c6118a708c1b183430a836898132d945b74c07912a23da602c70914b11b0e38286c314252d364838473090211ba59ac30b18a9231646285aa965311cc23a891095e71c2c38484068f8331145f187c094cb2f8c5324a55965229545794af197c62bc2265cbe3099529be5f18a6e89c731145f184e294e72f8c6228a728b73295459485b885872ca452a82c2954b2f8c5524aa397c62a8a450cc451141246662289188b6331142d844af94aa12ba266ca5516521332250cb2914aa128222dca551652116a433ca551652219a337ca55165219ba54fca55153d1e5e52a8b290f2d1a0e52a8b290d052a7652a8b291539135652a84d48843295421045e39652178a2efcb2914aa177a46fcb2911bd02ce59480b3166a2d322adcbe30ab516ae5f185aa980331146264b3396522cca598cb2916612ffe6228c4e93af23d43498517168121ae32a89d6806304bc435402b806200aa5fecba10bed2fee1078103164d27963fe832a82c321644f2839d02c2216226fcb29188a295460d84de94db2f8c4648a6c97f32e4c1c18804804b009415e4bf7907617244144b2f8b122cba5facb2914aa2a7c2f18a0715391446288850497e7221c2524bf1829617da5f7c8f90ffe23d25f6c79110152fae20c882897d3241c449853283ef20e43c28828817702ec0fb49b58d1e26d25f3c07700aa2b725f2c50906d104b609c812d10d50a4e47e841505252f8e69d849d1a7923565948b3311a916465af859097c31b0447f8427050a2f7e12a82ba8fc3052c24e87e114492f764838791103d19e64dc86930cf12f6e32d820311f12f6608a8bd7815a0caa5eac5d902d623d25e9c12f12e92a3647c8b5116ba2a325e8c907092a11b2163cc2f058e30c2236c90708da22025e7c28f11f92f361a18bbc97972b5c6724bc9920e12542354bc78ba61fd25e2c8890f49037605b80dd03ed24d617e893505fd2f0e5b2820116cd2f0613a8bbc93bb080c59c8b67168627725dfc33312c20cc25dec0a506652eee52a8a7b14a2135252bc4950fd5114e2298a5594aa02b452b4bb9968a2d645c84bb7952e309a5dac0a506612ece36b86d906c92ec61ac8baf810e0bd25d6c90310721eea236c96b08d92b164b9825515892eae2ed88489753225450e4441862a1d9c2204ba791e2) (ReplayFast.packedGroup 6 0x1a6c2ac403d807a2dd201fcbff13da2c3201ec6631a2e23ec01f8907198a23dc29087a111e2349c3c88895143a05e459c80a516f600f21d6cba70a390eae65f89a2807f2dd468f8d1b11f6345c4788cc311e618ec47a85d3007e23dc3f788770756240c47c868d142a198c47c868d0ba61fbc43b8895014a123c17f82f50116191c3258ba10cae0e041b486b10ece0eb423b85d50ee60cc21d6c48f11e6174c64c8ca10f5604bc48743ab912a0294481848f030212cc2318455127e0eac1d683d107aa32cc0bc82f5156e23e4045867504d6192c10586250d02195c3b9864e807f2dd46948d1b120623ec68b8cc3091e1284237857f08fe23fc47988f11a36240c25084cf1a2e00fc53d842115da2bfc3d188fb11ea174c50080a711aa2ccc59c8b4711d22d4c5988b430b22242405285791996330c0b7c48f11ee31a431d8cfd04aa10c4526816f17320bd447c8b4f13e22dec68585b901161f6c3468b891706300c2f18a19097e12944858a97181a21945cb8c2911122ffc48687a5123229c460086e519ba322c552476d8faa1f4432346e591f21db44fd83690d621d9c22785d4894323ec01f88f11a36345c59c88f711fe2bb450080a711aa2ccc5a388e914f610845a98b31168616444848b7b170e12fc26c84b303022bfc52889031996330c2478c6911e633f412a8a4d02de2e6447c8b4f13e2342c2dc87db1706300c2528a97181a29ac5cb8c290942137c5ff890d14e224646008c63166a31c4490896709a21a1456b8a6f199e1b8e6458424807f00fc5ba467982fa24940bd4535954e2cc201fc31111e200fc68b88fb198618ec47a853519821fbc3ce879f152514d647b88fb1a2e23c468d803f062214d44bd85370a7223d43498ca111e618ec658882b0fde331c3ce88771532103c33c89c90ce6145c18185110c4a1b9401d86e306d2192c4fa808b0682135c3b385d499632bb450080a711aa2ccc59c8b4711d223cc47b88fb1a2e23c468d803f062214d40888b311686164448489f1171212fc26c8aff08a61e8c4bd88ff1206123c2bf8c551986220469488f90fb62d3c47a8693099e32842bc8ccb18d218ec67e8255149a06fc17a8b9918f6016468585b91806178c54b8865110e12946068c8b1a021f04271812f171e241465888588a6b23d4661863b0a6a1fbc54c878a8a6b14d4660c48f197b22045fec1cb0392243e68088fe8a6b23d43498ca1091e23dc47c834f0d3220ac3f78cc7081e2a6428b83030dca1b8c54085348d3323d4349890311ee11bc2bf847f0e5606fc47f446b96a62cc20dfc8f911ea095452682f50eda1d9c0458a1906d20e0428a8bfc807f346c47d8d1711e22ce447b81bf00ea14dc18883cd0c4a2d9c5ba8cc311e618ec68e882b08321a641e6820b0fde2bb450080a711aa2ccc5a388e916f6115c2298b5316622d0c2c88b87097e13642598181091e33f447a8aff0d2615dc3c587a3198e18742078c8b19ba34a448788ff08a62bb457f87a316a62cc45a1863b105633746818cc311e6106434c8903091e095423582f50a52079c2398a25079e0e346598cbd007d06fe47b8b3911f6345c4788d1b1206330c24788f3037e11fc44a893f0a5234a45c783ab07a233041e6862716ce2dd45768a01014e23545998b4711d22dec22b845316a62cc45a18591170e12fc26c8d1d0966330c24788f319fa23d457f878b0f46322c235890f96a22d645b7890e837f06fc47c8d1f974a23fa235c48f1a06078417a43cd8cea25fc33841bf9a3e23ec68b8d1b1a3a2dec25981810c761a3c22981bf062323ec66041bf8cea1fbc263820b0ac2322c30e8b7519ba23ec31d8d170fde2a64415841916722d4c5988b43120623c4661848f11ee2bb457f87a31a0623fc4798255149a0bd40f081e708d614a451283cd0e560e346598311037d340e31d87ef153234a466188f31056106434c8aed1402029c46a8b33168e23a422b8591170e12fc26c87db091e33f45a789f1121f2e0c2528b0711fe09545268b991a1616e43018c030bc6243c6068865172e22245ff87a51232340c3cc8ca6987730ec6004d1f839e07345498cac9a3b18ec4cc86d711fe10cc47a85d30d262a4c32f878b04d215c62b885f69a37345c47d88f10c7623dc0528d1b1346330268dc8390dae1b6468d85371955346e08a833314ea270265fc8390bb617745d98cbe998718ec3d08cc29a33086c33a4d1791e2345668988fe83fb07f44884d1391fa34461a18bc09a1f083c4ec4d0593b23412686c7a106ba1482062c0ff12060d7459480c499d333a45b74ca9850e0a045d84c5b91ea2c040d984de975332a417f433d867a0cca50bc05b0d8d16e65898b15037a070418683130fcd00f65768a01014e23545998b4711d2115c47c87db169e2d745b98b87097e13642298b5316622d0c4f88b83094a2c1c60d8c27121a29e45ff891911ea23fc12a88f1120615e46658cdd1752225463488f319fa293417a8b990116342c6018c0d184616e434d803d1916316c6008c39185e30c450b86c114ea1db22dccaed1402029c46a8b33168e23a422b8b5d16e62e1c25f84d9160e306c613890d14f22ffc48c8aff11fe29ac47888f319fa29ec52885b910ca22243d28a71112e30046318c711242259c26884cb15ae1a1459a88a108b60b2c0de4d0b920610541a1803904ea)))) (q (q (ReplayFast.packedGroup 6 0x1c439543538ee60d041a943198ec60c643b58d3e864f16244fb428d851a0c9c6cbc08512552ee65dc8d02989303e46244bd181062f426cac67911e52c9611c896e936b29ec5288a9e86931e841ae888883af0d2447841bd936a25dc47941b996262c540de88f30fee23d40dc8b2483a7075c0e980ec8aeb022c2ba80ec8fd723e409d87ea9b2722e424e88f9011204626c6c1af008e18826bcc9550c8128c62098a30820f1b1c4ec80430422041c0784a6d99ba29b268ccbb315d20d9213ec28504f91bd64f786f508a11c5e47e8847161d0b26248852884fb09f41ad8717120e23dc33e82c91aca1c2438585c70ce21c5c48388f70592359438587090b8e225433e80ad1ade19d410d804f0912358c47c42c991ee19f41648c1c95cf1b1c3fdc24b078d1dd62e38d6e859323c405682c90e2e241c47b867d0abe25fc3ba87090b8e19d23baca990a411bfe0238c648973241c4488774885f1bec37f42c9809e09f421787b5177a12d425c833b04aa2b9c4ad82bd0592165a3bac6b90a651d7625d8a3a8dcb13bc37244ff89fe2de238ec20b08091c5e6c688f0880b013c68c80f085e3186408b82b282bf086c0af427d920620ec48188f704fa241c33e8775113e163c3c287170a6509f62e4836f120620ec13e88f70cfa240c3ae88f10a6e344425d89e711fa1adc3fd8d7884fb240c41d890311ee227c2c786bb0d6e23f4178871d0cfa12ec202826304f936461a180ab16592b160438ac49b1f16c448d4d8d89761ed26c5c21907b5271e4b781a885230a446a089c69a7714dc3ae45eb8cfa163c2f549cb939623f23bfc77f1a7528ce2298a329b13225427d45b78b6e23f26c3c8f70b1617ac13b86389a7b162c69e4d65920e22546b64ae7809e10bc51a825512b60af4478804f0f6a029427984b9096a3594573859700fe0b441b345879206211c2c3878f0a612c960da8366892f2c94483442b81560cca10ac497042a10aa6c2c13d09e5360e68c80ec9b0315e46784c4186ce13a402382bc8beb13bc62040c7816e031c55f415f829617d4222415d82ba057c4294d7f94660b4e5038b1c859f013c16982cf0b2d2e762478b9c9afb013c6704d7b8d0e19d237fc6ff122524de09e89369af32bbc3674d77891a24426bac48d07b52b1647c8491028e1dda206c67d0ce11016206840494671f3c58e8a33163d2b0e27f8ac2954f0274553411f891e2b12085c10b023e0af26b9c10b023e0ad26b8c13d07a2289211fc785047d35be33e83cc9a5b2ce45a18d2d11ed35b63d989a70a652c9e07c8b269773334c5dc4b6f96de340a6b5c6d919ff101c67f426784ce1aea55bc8f911862ada01fca9715ae309c01f4d6984361a3c0578d589acf00e41a180ca930f261c47c4d618e161c242038d609acb0cec5df4d63920e22e45ee4bbb91e229ac5dd4d6190fe1fba6afc019002e006c5134d5d91ee219c3ed8bc4970b05fc5588b84872f13941cb88d8961f2c3c3744d5b850208aa6acca0d13c9355e002886a9aab0cec1984d538c060e0c5be4d51867627626a7c343165935366358d4b968627c26a4c4f90c26129a51ec2811479351e0528bbe991b2d3c64688f89a8b021426b44d38cfe19d2256c4d309592b6603f80f4954724c462e8aa318e62b6260fc8f90d1a34e2507c539183d0d4e50783530ba9350e5838c26807f30f401f4ceb99d62df2036c1cb00d934e647c85990caa34e24f9c9b913e535064be853e9a7f0e5c4894ad1892a2b4269ec86b0c7134b6426890e814302846964d3b8d5e2b0a31ec86b0c79302604382fa975f12545d749dd93ba302269cc53f12fa2722305c9f118d51826304860b122505260a489109a6f10843d14d35987a3182699c48f1101323647b8b390fb63232698cc031a492cf645a8b3c9a5f035417d4d2d810a03d2682cd05120534ae6398c829633010c36343df87be2c620e0cb1303822c52692c799187730ec691cc1b112d335623f84770e5513de0e584f697232fec4ec40c581f203f407d80c489ef23e410984f693bb2d4447c8cd513ba2e42306cb130c1a2c52536c4db15e233942bc8cf5127629b2562c011001e2b1256dc01100262b6a2c1c7950b051cbe480876f0e5d348648484d888af115c26c490b9212242a68ec4571215134e2ad84d292332ffc48c4c6397fe318a630cbff18c1126624c8b329a37029c5994d03971212fa58fcb1f1661151e2a388fa9887310c47d4999933223ea52bca5711f133a6184849b0102330e12a830095d306dc5744c4786da311a659c4b3099d312e3c08c4a87e710641f94a3f86be28fa509c709142532c601980fb035e010c032464f8c9e1e9204dc7b5050e026a629c34113811b9630e86e498671a344f0459794d2165c4884bf3880e2ecc4154ba18ba626625cbca69150d156647c854b0ab12b3e07d8ace956f168c55b4b87855e16ca5c1c89f17662cd62c48888853f00e41a1829e81370a0404d4ab791f215345694aa789e603c213fc20b0ce100ae13f802a8ff31fe44ca49f582ce05941ac402b82ce00aa1f7c3ef19d927b65508c8318a5270e47c855991861a342ac41f58eee017c0fa49998d1a131a492cb6f17e5243e6748bb89113240c41c86b70d751b9e37789990dcd1eae61989c28ecf0abc07646e5976630841b246838bc62132327cb390d05128647c88c30a9a) (q (ReplayFast.packedGroup 6 0x28ec4784775920211dc4dd4717958a23e231fc1151c0118e647c814114ad171e2e38bc48be7114c66945c797b62f922e1c77511f5106e20d83cb128d15f63638b93175912d620e8e0b003e36621a6c4b50699155628e830089131a4c10d868d091223e2119caf506b208cc11544fd891e13f2214c64d04be191a0f7c8fd11fe1adc449858f0f0a1ef444481ef11f619f42908c1d015a10a40f787851582148431d87c507a6343434f44298afa12ec70341ef83de23ea100c1430a5907be0f7883b0f0a15f447f8201085219f4297821b0cfa1c24385843b1ba614bc6f380ad0be62b84244442983de1e145fb88f9022a2ae447a8e00840307bc3c28bf70e121c2c21d858f0b862db41548acc83df1c14384870b0b1e10a43be8555097623ec33e85c71016279c4fe8de70ce219d447c849d043610f40448bbf1b2603cc17d81d700ee0d9c10081ef0296170c5b682a9041a23c41a187168403080431c455591e214c651d88fe88531c24385858f112623ec33e85c713ce19c45df81d711e234fc47e884708521e3c35c82a91c3110a6385870911f6171c6f38d3f11fa1c1433a821b038a245c298842911ea2b9447c80890aaa18fc31c4e198a0e1c5a5f2c7db038623e41c08bc306cd28864798be51441385e3828a81120124b63c98c20834b23d40d2892d034d385647d85c90d1e1bda469c8fb11a6379a709c907096e11ba05bc0b7033d38462e0815b8f22215c417414982b60522707c7851c1d288647985c11472288235fc48f0d7d12e648387090971383e449899e9c1b0d046cc4e0b883a371a49bc40f120d10a61ad8429146a190c49b84f31c13010c078426784d2099a703c285065538163e583589c0711fc22a881e9c0323fc6ffc25516c11f263e48cdc931b2f5431d898d1b1937f6483847706ba0b226fdc49106ba2b7a6fcc4251bef0c2c63f4df5920e1e143ab4df392060d746e3c90306ce1b1c6e34df18296051c32345e591e6171c2f24def881e28426f6c49b176137ae109804f035136b648184090839366647884f31b5a0d9a6bbc4831aed32ee47981330356365256ac907151214824a9c25512a5121665d84849297114c56a42c385862954479449989322c4c68d8a0115da2bac4a58b148ac702b42b1435386860d4a54ec26512010bae17588f0837b1a3c0de44ff832a13fa2efca9d0bbd361e6c388f29397272c4794ac3839e2b0a615c89f1855364e45b8d929b1b363447a4291850a3662136c26d052135be6b788fa9acf359c4784a0f941e24026f4cd33120d134e26988fa97432e8447d4c218e063082616c7051859218e31d8862952b0de40e48a94933f241c40f899f0a6526164c288f889eb173427a409f80e6027a1a6c2090699350647c8d410c9915d610d8574809b0a1c0264de7879a23ea51ec37714791526383854895cf2b9c5af4de5836e074448388b70c3d378e00d801703713786010801d0371377e1a4829c9bbb23d415682ab049225bc0d14b5b8f22240c3cb889119021f145ad49bd909e26f26edc20b1459376644988f68b4f147449a45278a4e169a037c8f101f201bc0674b7f96fe23ea6ebc83f0b8220aa075c7851715026607580230131375615d8037056510f6044843c97d31e145f4497192e223ca39cc49d0e71374e47d840d8b921032605c40d11f52b566058ad49ba313a46e64dcf814a23c26e6c8ff057224b415d4d6d9ada241a4a3c3c7128e0f0a451c2851b750d8e1b188a29b9733f447f82850e0a37264808dbb11e1371e11c893e817323c44798039017132ee14288fe821f011c280410d821e32ec08686c6950b013c2c942eb92020d040388dc5019e0bac03b8a84928303e44a04dc592020d0403882e69b871b1c48149ed8422040c1104129879e04a46648c7913d9370612b83be8deb1bd44154dbf82be36f64a4819e9b770d045de4db9907620e4479803911f9269647f8433009e26945b04db78f0a2fda5afcb5f08d536d6038806c9b0325cc69dc24b0a4527be47c89ef130d28462e48a1099cb31cc651c921154224c449e84ad118a1e9c67a8ce515ae2c345c6c30b1905290669d88f69097212c5204b8b90721b82573cb1d0fee11aa56acaff11ea23cc57587f719451d6e5c583bc8ea71d4c3ad891291b7124456a47fb89e60f543fd478395ce0d9a123c255171908b611682468bbf177c63545ab8b56236c6c08782926f0d9c36389368c6701d446986329b67084c5934db191ea25bc1b3813d157d02e647880b909e6255a6d7c8f1035625bc2798dad80e6033a494c929120536ae07c8ad89b5301c4067490f835606bc4b7824d121d2b6e0428ada9b4f2c1406a4da5843619ca4f9c3650d7216244f94da38346052c3108ad391f22b4a6bfc8f90112084c3f5855485930b244834a31892a05e24d2c95d05690d361a68a308deb269441444518dea1bcc2284b5f919623d45808b091afd0c265a18a8d16be1c7a04fc30900fe03e404f4da180a212121a2c7730689367e24d8300882f0d643fe804b0b2505f620b883f02f9367647f825516c202145064d9b84aa2e62640cc811205366608a827503ee23f22f0c135041600ec2f08176921f319432045df88a6232c5848b1d168a177c48788f686e70dcc1b880aa9a7f02941a18bbe93fb12ec37c43b591e616fc1da49f791f21a3c4fe476b80ea) (ReplayFast.packedGroup 6 0x95c1248a1311e225d648088f315020d0423189af15b63744497c16510f704bc6ca47f991fe1daa3f5c8ff0b8605e447845ab839e074447f85ab17661f6647e876b9a2223c22d5c1cf0b861e4441389891062199c479841917aa1f5c47e8cbf0d5111e64818ccb199e28dc3d384790b5612b2354c9030f22038c35487090d872b2c47b46a991e232ec4798791063202b448084770c721b0c354886f06821dac4dd89af00ea00cc5c246c391e2240423b8639197623cc05683410ed626ec4d7807511ee0e040198ab10d8518e631c89008faf23fc3c88319015a09d419e89010e12301c564476b91e623c465d84f30682033a361c86b10f518e6182892e81ab084410c80d48b8712ec0568e0711fd0e7e45a8b36863323fc47c8089092a02b41cf85610abe23c43ae8d1102f223f4109804f1c5a03dc07c831911f236d45408dd108c618e218cc9010632118c293c1c916b50c6602788f901121fac1b3811904921b0c1808cff02460c621cfc8f9015a055c478875d02f10c6631d82b482f31e4447a8bc71a25038e07188f082af013c65240e381c612ec29840e3916e22e447c8157134e1274056831908c60224115832b02f223d407187f88633055c45b89a711721274056822b1afe23d2115cbc7157a23f408a83430665055e47f88b70abe158445c88f910da127405681571c9a1dac25d84610456174c2e488f511e62f5415882899a9e23f2115c8b911f239344d38b2d11fa1b5c5e386a10fde37bc47a89030fae23cc6238a130f9624020abc0ad165a23f405688b911f222dc5b4837f1c9e118c3e589010abe12ec2038de7096612dc22a846112fe158443c886d134e22c424e8cff178e1f6442788f5175604d414481150666075c72886bd0e561ca411e822b073a0e7c0ab88f709a6170c18c88f305f6013463a4289815a22e447c8b6906fe393c23187cb0abe158414489a7097633fc20387d911ee379c3168baa851324045b4837f0abe158443c886d134e02b43958289116e25fc2af88b911f221e44d388b1093a021c0e582fb11ee1dac3b184bb137a101c2938de68513340450684bb08c20ccc1448def03ae23d447986bd009a08f462842b1809a074472982b112ea240c09a8a4e9ca7000c3e58bb11202095c5094a4f9072293a728c62d11ed1f2e53a87cb1419393e45c88f90ed62d6e0e58d008ed725fc2af8561116e21e443689a7116212740568a810656140c480811511fa23fc7038c1d050e0a046f78b5b137a23d44798c47141a2ec4043845f04ae0bec47b876b090e1d8c33a852789a619ec2934e4d88c62ff2021c8f90112084c3f5861709e6010c1b34e4b8b9235ba6dec8f50866051c3f88213009e36f260bc89f182d2b0e0e8854315851b4624786d09bef315c48088b51bed36a647880ab1b511de629c86570e9a1de24d9c8f90d1e26ca724c1b311e900de01b80550b65391e1ee86ce9c8b10c41ed47f191ea013c21987f09c87118c08a87b511e139061288522864320a408a8464863b0c8418e81ac9c7f04fc1e883c09c7b173c3c54e3b91e606dc0c988470a0e1792596cb2d068623c271cc0a51891147628e83671aa20bfa71bc115066538be60d8e2e9c6b241c3828496888b36f42224e33983623fc5cf8915186a2a5a717cb071c5d38c608a8275171623f2717cc2714f1071e0e38a828d9323e424886c88087010c07b4e2d81f6011407b446588ca23fa08bcb63022e186201ec305024200f4480428391fe093c14142fd85fa0bfc045849d0c8d0a0e14182b29c5723d457f87f71c1d38a61848cae805f19f401788f29aeb075c1984b19879e0f4427980f1038a2c624a5c94b10c902ee05d88f8887310e46ba461791f2020430b81f2980b224460248338ba6215c41943f9822a10641fc86e09c4f052c34b85f69c4b37541b34e2398ca0f1a597cb2f12051d4e3a98c789c43092c1e78946973f243460d8c2683c3123c5cf41dd83ba07840764e1f8abe1872591cb2306b1387622987a29c3712cc25b89109c330e2c1c88d94956b13cc1ea824d0c81277607c807f01ed1fc647a814715691ede48186b30fe21eda32ec9dd18d506160c2865c9c1f2c2458e47b78f6e240a06ac90101aa0ba26e8ca0d1b75149629288f69b2720a437a837a9aa3092447f4943803e008400d890308ee37ca0f8c94303e13076142827511fa2fae3c88bc697370d1c6a84607838e181c479411381aa147410381131735083e1078b9697cb23ec34980ad198e15dc2e689b90bea2a244fc850a978711dc483879114d9047e219811e96db2d745b94ae59baa3192401c8011006244a30bc05f011a0bea308cb13162a184430b89128cc30a143304ae1880e2ecc0fb49ad920622446404983849e26b20d2c13b035606923dcc7c70f711eee47f825116c109ae47c868f0a9a09aa1fac7a107ea2faa330c11504ea19823dbc7bb13061eda566c5db18952b16707890692a318ec4a847538ea631ea560c1231b991f3647f82751ba1070e5e187cd03852af62e98857104d13f623b84fc94db11fc23b899e817704ec05d478d91fa0d2c01c878c821f23d40d7810e948308d46ad4049845e0122330c79711f90f7647b867d14810f5e5868425048229b21eac3d507ae0f7453445a1962a2c4c5b28b6717b619842d0445d9932117456d4a57957a240a405c4bb0f1f))) (q (q (ReplayFast.packedGroup 6 0x30c47c8c47141a1c5a061c33303ae0cec0ac833b0c2e23e422f808709e201d406180bd05f607cc08c813b12e205c44b78367026a011c03282d103fa18d20acc359049e05640248dd519710a9e2ee803102e909fe1248ac10e19069e47a83e712de23fc1b3804704fe093c0d3835884ff1f34159827f11f9069e0b28141034d09fe31d8d6082eb0dd42bb8547098e23c447a88f904361ed424a8281052226544818c47141a299c5d880ab09e2092409d82a681ab331c596404391ee345c4788dcf0e1621e447d80310e12101c1fe83b107ce21fc382899d0086101c1bf80d5092a0dfc47f8281050e09245d840d582ea23fc00e8495006203541408287176223d415582ad132625bc2064175880e23fc08a803104fe0dfc14280d5141a20a447a8419054e0cc423184c713d2086c347896f06ce13c4019814b02e9010e47f80d50eba358447f8d4f11ea013420382fd196618ec018827f0b060dfc26387b5066629d410d868f08c6118422c84b703ae0cec47c815917623544021440d8276067a1fec8f90d1e2a3c2d182a509fd0a9e5068281009a12545d8899508be01e415082ad017a030c153415991fe185c47c824f1ab6012449a8dcd1baa08f402083670d8204ec09981790e2200ec0ac89708257050c09543b191e221fc382870b0e12029447f8d4f076223f21f3c8ff11e621fc382870b0e121dac47e88f107631d744c0843b107e04546508bb30fde118422c85870c760ec447d845908c21d7421d83e70062103447b43e79ae20f9a1d8c8f51c2215ec21a8b9d07622b921f3c69f04aa1bfc190431d8c760ff441542ef8bda23ca11cc8f109462f3c0664117920225bc11c8117063a0c941774339885a18ec47a819f1292254218cc8f50436052c6df42fd9206220c2c4889310721ee2174cc4714190ade50888fc8457013c5e8421f822a36ea0bcc6e711f902de06c80d7016e13ca071c7c70f79035660e87b5066612ec1a18bc711f900c647882e918aa240447f85c302f229ac06a87910632038c17e821f0632170c06a88f111fe05e4174890105fa240c05687910456344447e804f01c60dfc5b4803111fe0dfc4788d1111fa240450882a90d8500c64798e01056e05941b684630062050a15bcd55056e086421c42b7920623cc0978165196631241b68791089611cc238809511ee37746168a5914c61c2c6b083a3080e18ec20c8320843f087c04288f7185a31a415b845913210ade47f8d1111fa0df420387ef0c760f6c60184531196346c05980ad04562d7c5a488e916720c24485884f10aa23dc3ed80850026332c4818b011916013c5288c1b19fa2f646b483311aaa2844414834711e62bb4669883d036634b45bd86751a0631ac33d8e331c5e1efc2d88c61123a31c45508c83161a2b5c15b821304222d3c64683e7190e225c4998c5d18da31fc2128ccf19ce117215bc0ad01de03dc2b78b69017a168c0368646843f0c642e188f111fe05e417489010f22344447e804f01c60ce42e48a11043e168c292416791fe0acc15b824f013a059c1ac445d88f2138445488a109be30bc61882c714f61c0467c43db8432123425b83da889723cc0d685970822365210fc21f12022a24361433991fe2834479804d06b2093c159863b1ac21b0a17ec8ff1a2223f43c8889115921c2c2038ae1189623da174c8ff0b8605e406a87910632038c056833d1b762a0447e811508c6118422a8a1115b637441bf8b6902ae31241748ae11bb2097456442e991e60594481803102960ac420c88290cd6327c20342b191e6240c097816512522c946ca42a58c46193206ac319015a0ba46028901067e0a942e488f30fd603540d8844a81ab0c641748c0512020a942e488f317aa1fac2d5881b0cd6215c31d88ff009e06dc0e7879101c602b4478845d01aa08f46b98ac305fa1a9c4378a81067a0ce4231846108b20d0447e856f056236bc3338646867f12cc19f8330889702b43f588ff01c60a943358319009e16ac42b85c911e62f5431d8621157e052c323842905d23014480881b0ade06dc0e7833d0ac623f42b286ad08962b0c2a7445d86320ba46028901015a1154540433d84ea0cf2174c2a50b9223cc5ea87eb0b56215c31d88ff009e0c64071890308ba18c420984110d520ba448182a50b9223cc318841511fa104420980e30fd616ac40d866b0f2202b45098c2105f90ba647880d592020ba406a898b0a011d0e0a580308d5306dc3f585ab054a206c11e8ac30c7623fc0278d73120617244798631082a23f4208841317aa19ac42b80e3015a0bf45098901067215bc4788341135e368a19cc04f02ae0ce4045807f0c8e25bc333c14b157d0ce60768211043234bc22c8d7706720cc217ec63b11fe013c12b87dd056a28c417e86470262022c2b7874301da08446bb46318c621fac2d582a50b9223cc5ea881b0cce1aa2318c7d711f911763c8847f16422b243848900854f25bc0328366854b23fc0e781d10b861e4418c80ad1a2e2ecc31886a11422106447982a7047a0a943558ac908fe262447842a791fe1fac2e187911a2e073c0e88bb3142218c420c86a1120625fc0db8ac30632038c05688f112ea0a9c564847f08ba301c31c445d92061b0c479890108ba0d046e889af125d25d6509890108ee18e44ba4989920236ec5408dc508c224a4506497f815a) (ReplayFast.packedGroup 6 0x7940f580ec90170d942038b788fd7086c346806b80d603ca3f2c2ed11e10ed6479867d07691f765e281670c9d1f5e6078798873f0e7c6fb43198c96261418c86488f9f2dec65747cd891e366a3e5cb7d11fa1f9447f46038c0623fa3e3c8ff050a38023ddca5b0b0d1ee622a87b48e2f0f4438b477f889638ac5764035868600d238bc13f077d18860448cc28b9b1e6469285c318ba0fda20dcaff0c410fde66e8ce509c10afe2e18a5a82b323f415f815882e70a1412a835b0e2e05cc36384271ba90096029802482e7126c0ba88f50eb20a140b985cd120e12ec5eb878a82e70fdc142808106b6095420d8d9f1b9e2fec195833302e62a0a3bcc0b111391d662e988fa8b9b23ec142849b02ea23d46d0835b14be052c34985f7102e173447b889511e21d7438fc99f1b351ad664b8a6108ad1736674890082bf192c0af8648802b1734442401391fe00540098a0d0f7516a607d8e08856f045413a82b68897112c58e8b1f129a38722a9c8fb0ba61e2a270cc55120233745324445888a23d214dcb3911ee2e8c27087db16a23252131cd8704c60da44d886b4806b00d414d415782ae23ec2e489610aa6240438f88f68aa7055c47d88ff0f2212ec13e88f50aa61b6447b85a915a9055e0ab85c911f51d5658e8a070859092600d82490b4d1d2e64a8a0708b906d64b78367036a0bba0abc157107e1e4441481151b911c7e33e89e714ea23c20abc83f1c2223d447f88fb11ee19f41608c0b112a279c0188d6302ae23e21b8c37104a2297238bc427128d1c4642389fe8e1b23fc4088e00861b25bc186831303591c0602785f68dff123c12a8c988def1d2c3048d488d93072436446e7891e26422f5c5eb11e51b0e6578e328d8311c454646ad90e21d643aa83688d5337846a946a782860eec64c835884e323e43468646846f08dc138466b91f600c4263466796b22dba318c5d3098d10b62168b1d163e253469b4621834e2c2458f8e2b15da34da30bc457192e2bb43fb8e4915d507ee46f81fa83fb117c23888e902e207f22f9c45f08e223a454681fc8bdb295c47e4113822623c2257c1a7095d170e61f8c608b5730fc6314587987e24622c1cc3d18c5133626688a08a9f2c1c5cf4525960e30a227fca97173d13c654b8c2889c32dc4635449989322d1a25cc4991691125624c80b288f3346c5a344719a362d2222fcd1b01650b0e161884c88bb0b0c432445785862d12225c4530f9d10ee22988ca885b10843e7441786822a72190c65f0641061e0098da8830b061c0c242798dee23ea119c27904650ce642b8338881b305c48043fd850a38c21f3c1431c4d0ec642b89508747250447843a1913621121b7c1cf09710c765f489068257059409542fd822a0c72160ce4b11f509b62a2877883ff1b5c49641a584da23e2072c7030efd03765bd84531196346c53d80c314a22b9c07281ff08ae32bc0d280dd05862ae4576427f8b9220fc37a41ff81ca07fa06ecb0111ea29ec5288bf4812f2dec580849911f22d3c04b845308ae2d7c06e411991f60b0408c8b0109320bf45af80e516922dec13f42fd8842392c53d42c182320a620e1c535160212640e142b395322a3a155cb0902ce2c72153cb01093214d45a480e5169e05c42298bb91a410a6658084990a6a03945bd8457195e070e2f981a4823323ec5bd82990cfa114c4658d1b1c9614bc346811908ae32bc0e18ae714d6030a14ccaed1402346c5bd845308d603945a4827f88ae32bc127cb39061107ee47481fa83ff115c0e18cae83fb32bc22b41fb9c52115a06ec0dd195d070e5a48a8c834f108446541a596922d142c84175828e2d520b8c8f9169e1f6c5b6416797b6378c30d81c282b308dc14c4119816623a459c8b4681cb02cc5a488e881bb2d245ae871e818729ec52884ae812f2d3c47c80b311da23a43ed8b3b168d023e51f80aa8087010c043c80b11fd010e47f88fb0fb223fc061870500860f9c43c887f0e161c242038d610c76021c21687f5067223d406e837f0126025c047813717662b840878829083203941b38e3911e1021e47f848f174a095447c82f50116035447a868d0c8e052c2cf80870da1039647f824907420ad206ec8f5015e23fc5068b63049e105c3fe816701e1035647f811f1b39030e38288790e161c2410d88fb11fe202c20384c701aa00c447e8d61091e2e9412a863b19320bd404580e50c8e11940a58a0d06f21b4201bc03706cd02ee1058de68087010c47b408786ba0dbc5708902808723ec384870b080e1c14021848f11fe095417a808b10f2030c1bf808708c212ec47880bb0ffe2ebc47a8a0d17ca353c47e8d610c7615ec6ea875b18c9030e47d87090e16101c382804307ce2a245b4817508c215dc2a38bee810f0dfc247825505ea022c47887b51a020a44043890306ba02ee47c8b7715a5010e47d83e70e0a1c2401880431512177447b88ff10160a9c231846108b2115425b84b3079a131c2bb854711e2082c10d88f511f2030c19480bb0036008413f40bb81521c1447f861711f223d4544837507ce1c2c384896f034e04ec0d280bb01ba214c0b281ff03f602ac1278dcd05fe2aec16083a315c223f2061c45908c61c1447f861711f21c2454485dd11e212cc25b846106ea0ec41f3887f133a1c2c6a788fd17662b846b08829120618ec20c8c470f96)) (q (ReplayFast.packedGroup 6 0x2d541828307150205ac09e814306ce289c1ac8047021e081c1048385030e0ad40c18149078d00fe6658c8b1a9e2a84601803f099500960708901061631a45768a0108962dec0fe847102e232bc7198c570b62246c60d88f111e606cc47f8bbb153a38043c08c971806182c5db85c318e2320c13d8d2719fa15e4012849d1bea332c26884cb15ae322c586427b92061e141fe82bc81c323e407088ff04aa225413d817b122e0bd454e85331b3a1c241bf8bd281c322545768a0114d6112c5bd81fd08e205c46578e33183623c447981b311fe23e453d8a9d1c021e045288a591806182c5db8c0d0f76308c645833711fe013c0528dab1a4e10cc67e8c690af2009424e89171bea1e846658a350c06038219bc90305222bcc18e42d186ba1a7a118c2311b210af6480830b18d22bb45008a6b089611c40b88caf11e606cc5808e1d192e182c62b88f90fb62d3c55882bf18e2320c0fe854f0b62246c47880a514a223fc3c28893122e013467e8a7b042235746938c8b067a0f5c6988a2e8423095464c80a5009e10cc08f83db12e6226c506875b14c6319415e85a9059a0b441088e1b066d0e463d08a9902f628d40de867306fa289c1ac83cf04010e2e347843311e602b404781bd0ce60d840a18d5f14090a7e51f88f1009a0954219811f06ba32cc2478b9d0d3e023c1ac8a4d05ea0f2c02c8113096e13f20bdc79f0f3a2f4a012c04f014a36ac479804d04aa10cc5aa8c99027a050c5068d7912aa1e0c01283df07222c64487838b031605ea13dc70b069d08ee33d8d7a846b32845d98e4308c2139c3a1842a83c309d4480834311e610545158cbb04760a7a070cca70b0502de67088f9128224041858c69014a0d0471b8c1b18ae23fc2e18c7119061e44413863b0dea106455e8b0111722d3c52888f303662bb453d8cfd164218e414981f71996134405b899316f6322c4658d5d14e502de0528dab12de02bc07780f1154e13cc05b89f5026608d41cd40b991e2338447c8941120223cc3c880a5068238dc55e88b91b5605ac198802b12061df401884b7067e1afc05c8da505fd00ae4788ce111f222e43c88e03128224040528a75191623cc5a78abd068236ac31c896f00562504480830b18d2315c53d81a715da10b423888f303662eec64b85910fb62d645b7845f11d234844788a5114d62c0443389250a9e16c448d8c03131631c46418b0d0482303447e88b919fa2dec6ae8d31145e109426d80e10efa331401881e081c3332c6678a6f1a4e232c07088fe805724044798415005608ec13d8d951b8a3362561cd570c91294e41d8785064102e63c288f3174e36c46628a5311fa106405c4ac18042007c3014abb83aa076c3e541e983d207e43e54775802e0064301452f843614ba1c3c35d173a1dd21c2c387070a37120f0c44303c12ace48388b90ef92ac64948c0e84c723cc2c7889f13c6098a169c2d308952abe6018d310f3216aa555c59d0aea05324aec8f918621394228895c954706946154a9d91fe1bfc49649498b62262c48e8aa1154517b664a8105153d150e08f8d00847f224c2a1823e83c323c455385ed1b310386219844311e21afc37384f303c22524019821b01c219cc4ab495d915e0c623c6cc9708ae2a7c5768ab916010d2e0558e04852723f401c834b04761e344ae829294bb284c5ac415f91f2151432b815e92ff2b344bf4a59992e115c54f8aed16022aca3a4ce3b0d9e18f629b88b70e9218f252bc8f30cfa38ec72349c78f0a292a45bc5370e0e1caa2f6cda5174d16de1378d75149a16dc02085ec83eb07d44e34825920e22dc412489d98ba2272527c2111a5d1a0e341829a948330ec62e4a319b6a374250dcb090ea9167647c88c30b3922165a888849427115c5038c96806b23f413a82c5006924a64948bc486c70a1425d8362846702a411947fd8ffa08ac1ac4a118a4a17324ffcca70b55214e480870510a527966758c24876f180c65342e984560ba2178c3b716c104ee41c86cf105100de31d833905e2186409d8036934f35c43c149a58916362a4cecd430b85059e5d18167053526466098bc49317303415f4885992e22124c4cc970d0526060b58de692ff224c55746e58a921b924bac003080d25c669a82bf1a86303460c833d180516ee60d8c0f190e1eec61185ab18e2248450d8c5885ff0edc2dd848f061a0bfa0bac49b02e904263638109020d25064a08bec92c3051c219844492a30a1415b494d97ae19c21b5c36b148124b647f892c929316ec0d781e09283010c52c492f891e0d74237492d9c02047c50642bf8a4a0afa494cb391929237e34781f48efb241c3be875691071a44228478191fe09544d243bb8f02220a1dbc3b707761112465cd290062349a454c91d18ba2a8444ecc7310e1226e2478973078d211631d84271089225e349895f11172bb422546b595fe23d420d8a9f0d69164e37c8043111500de2c980368b8734d453b85c2910b2d6414d458399ba160c2708c71194501ae47c807d00d521fe2458481122121c66658903073e22d42128c85199e337a437c7d318d231b2429cd89120107ce10d868d03e5128e47884a310be08e401d8b0e838f2c4c58a81c1038e06e2426c5db105121162198aab104d01960d7804700c9206e0b88b3b061120464f287fd1b2e2832380cc0d09e107ae028870083cb) (ReplayFast.packedGroup 6 0x9d44df822d021d062e01288ff002601944788903113e241c12a848f05ea047c47e88390d6e088447e8065120602e447c88f30356062c118816b037a157c09d86cf170508c601288ff017223cc483848f149a12dc6cd84b3061a0954219804f1a0e1402110c54314ce32840548059068222043d085b6816f2404478823116f6280447c844b08e205c465789010616315c22f87db169e23b467e8c6911fa300c68e818b160213fc70e85b1192e246c3058c0d131631c464183d7016d062e2e98c15188604c63c386a080cb00944838013091e23fc12a843311f202e4347835d05a22d546b8895b0296293409b82f518ca022c29f865b04f623cc0d783cb096e23c4086803300ca04c448882071abe062c110427b9bd201642a188f0840313543a541ab832a06dc2ee8546802723fc05c88f111e600944838d11014a013447e81f90026080448180b911f223c447f80251a2223f460d8c0316f623cc0d98aed089607e45808e1d192e182c50081fd08e205c465784ff176e322c352877b19921f6c5a78d2919fa31a444f8c81035616ec494401392020cfc11a8012840323cc10080b911f223fc01289070d1e26040de855f0ac215bc30e89870c46202c00189f50dfd080647f80b9004a241c10080e981d21b9a11ac01f003a005c47880a51c190806012890711fe078405c88f11a2223f4052804f13ba23cc65982ff03f32f1c2a985771c3d078625b8438821310cc08482d0817323fc3b58aed14f610b45bd80b9004a241c47981b311fa300c4788a6b1776325c30581f9004a241c54e8025120e02e4480830b18d2315c6018aed140229ec216847102e22dec65788f303662eec64b860b131631c46418c1b176e23f40fe8e330b62246c47c87db169e23fc6948cfd19162c341208b39192a2f14539877b178e07820fcca9d12020c2c6348c5715da280453d842d08e205c4657898b18e2320c0fe8e330b62246c66484d1120600945288b4f11f223cc0d98d2919fa1dec5e38b011aba321c517868515ae2bc437141ef8eea36c20f0c8f1009e23cc052804d196636ac00940b995da280453d842d16f607f42388171195e38cc60d88ff169e23e447981b3004a34a467e8c6911e229ac5dd8a51192e182c6a1817d0172240c664877b0d4a227c3fc88fd178e32045808d5d191616ec0d5c7c90cc2380205cc17d11e223fc47c8025120e1fe447e81ab178e1a3405c41ab809e02946d588f3120e32cc02680128173095424789f90ed9004e219848f0dfe293400983db0d4e0c3405c41a19a2223fa0bec02502932a744834137920e12cc23a892e821f2e74620410b86f204b2070c67d03b607e469e40b993ea2afa01fc60b151500ae026836b188e26541a540259a3e23e447f80250172009447f88f9005600fc07088ff004a00ac33e852f009e10cc47880ef010a029458c80311ba10386481863f1b6d02e64a089010f22172433e82b7129a055c4f3809d867a23f201fc5c90cfa1a3c1598cc711e20adc53a403186c20802015c02511fe240401585c91ade29ac21d8a7b11e2030c3aa847102e2013c47c867d0a5e03bc042807f011629442bc8c5504aa10cc2e48b4f19fa2dec6e98ab9012e32bc0568b01080a16a454f86c714260b443058d270a9e16c45298ccb0062013c2198445027a050c279804d141a255408583de80632bac6458d4f11fa300c41f898b181a0c8427087a11a62190451a852d1aba1274279814b0c362b0a015c90310761e040f74025804a00ac3c888f911fe250445c890112062acc01887d910721edc01f868f19f20e0447988f10ce606f45d088f10682013402780a51b762a041d1866108b2118c31d851d0356368c0d1808b026e0ee4591403f91e2013c6dd80b9052100ae5768a01089611c40b888f90fb62d3c22f88ed11e606cc012879111e2250448088ff05262f1c5808e1d192e2d645b78d210616315c67e8c6916f6182c2a785b11236322c015868f007e009447c8c8b128224041858c6918ae2bb4500844b08e205c43ed8b4f11e606cc3c888f111fe0a4c5e38b011c3a325c5ac8b6f08be23b46908b7b0c16153c2d8891b19fa05ac0f08c03131630346388c83161a090407088f9004a250448088f30f2223c447f829302d6176c45c8341145600ac3478b210c7226bc0188cb306d619cc5138133197605f4208809d022a08d204ec8f9004a250448088f30f222f1c0b588f111fe20c431d804f014a2a041ed809d08b203a452740e19a4e2acc6658ad714de333c21280b7945e34c4494403f898e19ac4658ab31836332c6a18aa11672338c539402b91f200944a08901061631a462b8aed140229ac225847102e21f6c5a788f303661e4447888ff05262f1c5808e1d192e2d645b7845f11da34845bd860b0a9e16c448d804f014a087c5588a810a4a00ac0b580b6804b23fc47988f901c22404012803f12062a743c28e0104aa10cc4498df507fa0a4448b89cf02d6341c0d0403f91f2009434788f101c224041a088f311fe01342198a3f14560e4447f802511f21a3c47888f301c224041498341145600fc67586030a8204f424e8b54807f09541c5829f1a4e15e41858c6915da28042258b7b03fa11c40b88caf1c66315c2d8891b183633f401f890111e20d0451588f3052628fc02682550866224c6fa8839122e273c71b86e11052))))) (q (q (q (ReplayFast.packedGroup 6 0x109426d8af108862f0c08b8299033e006c11f4047802606ec44f802306962b1447f804d0866068447e883900ae051c118899501aa152409480470756364c2ed85dd09de12442ee8407131a205411683050d8a01e44b941298db22ecc367858903790356118804d030a1ff202bce010376004c47c81a111fa1adc41c88ff0046227c5628115027605ac2ed85d30bba13bc09485490d1e15343678d1915460d4c0f7832911fa2a8c44f811511fa20e435b835304ae10cc0278443056a123c06a892d0e820c040378057053d07be19881ab8152150a094ca6b0876117c47c87db169e23b40d08c03069604ec2e485d30a6a11c40b8890b004606cc5768b011c3a325c12684ff16b2004c0dd816b11fe271c69487d3158a33f453d8a5110ce249460685250f762dec6458d5d155e34c448e8a51050229ac0d58433009e110c5288b01009a29ac66e81b3046a0a640f78b39003613342208c5f18e60fdc09482fe8357315462e8c7319060f5c1cf8b3918b504ee08a834b0376004c47c81a111fa0c842a481ab02750c8647f8115069606ec00981a111fa1adc41c8023158a02941908c9d051e20a43d08bb5096612dc247838701aa24aa190ca6b0876117c47c87db169e23b40d08c03004606cc0618b1d08e205c448580a514a229ec47f8281022a0d2c0dd8013138e34a447e86b7107210cc3e9889f158a33f441487a106ae075c1a08347064a271437883a1066e26943e78a7d18362dec11d878d09fe182c09a8c2f0f960b3c37d858d06422d343d84357869604540d088fd107220a43d080a511fe004c2198ac5176a12cc25b835707aa1a7a1c3c3d508661fec09e8a2486af1c740654135981a33345408c55191633744a4811f102231240848cc8808f004c0dd8549004601345628231132a051c248889f015202b44df80ab1b0227d42a980470a460dfc6238a95025a095c09a836706ae131c2ee84070d9e13bc3578ae9101e1aea1abc21b11bd0c1620386af0bba1b3c243857d1b8106160528184837b1adc41c889f186e06f46ef42eb8b622472173c443053106161bc8184853308d41a0896f09e6067c13dc18706b106ee05281bb0f4223fc3ff8013158a23fc0dd88f904f606ac367837d1202047c6e8427b91f21f6c5a7834b00262b1448088ff0876117c4768b7b067a300c68e8a5114f610cc01181bb0f0a34a4645834118ae06cc67e8a6b046a030c58e84710f1a05c4126860b09fe262c60685b10a4a0b9c60d830518462f1414c88ff009e0d2c21981bb0f0a34a46458c57004633f433e85c904f22ae4202821b01f6111413d813d076d0b9e009834b158a240447f8b7b14a2008c0d98a7b14d623e421d80c3163a1e34305847102e2093419e8c03181a149462b87db169e117c4768d1d09fe16c44c5843303761e146948c8b068233f43d787ad060a2f1414c8013158a240423b804f08660d04011867d0b9209e455c86330fca101410d82e702423614222429995da098e59c8200847f0bac6e8423186ee39020fac491086601346238dfb04620d74146878308c601e20ddc8ff0866008c0268c8b00260d2c56289010682315c0d98cfd014a36ec19e81f5022a0adc1fe88fd18061f6c576888b16020a646de883916f610ec2388e1d169e21344148171192e1774657860b047e13fc4c58c0d1a5216c427883051251067e0b28143157d008e0cf8023036b1dec479883b0b9219f4131419f8696008c3bd88ff11e6240415b8dba8047008c47f819f036a344a0cfc19f11f2004c5628023113e23fc21988f30b1e344c6ef888907a61c420cfc0130696008c44f88ff11e620ec2e485eb0cfa163c4f18b6b1c2a06ec3388279157208343488d1111fa18f40cf86a10e2232ac2b1835710c613142b341b591e6163c52b419f913e23cc41d867d0b1e17244f18748804724040dd88f900262b1447f8023137e1ffa011c901037623e40098ac511fe23cc41d85c90bd6163c33e8147068210cc33a83cd043617c41158db3159e013c3f88bbd067a067c01188fd1b0206d20ddc01306962b141c284b7096623fc479883b0b9217ac5b5867d014a385413c8ab90ce2086c106804f080a03fc07e83d51b7612cc2198281050e0adc3d086cf06fa0d640a1819f144a06ec43f4385814a2a021b5cb69151d0d2e00988ff0eba2b12146c04d05190cde3a685391aea1032190c8f9034a1a44401430791f225742a287ca860b315c60d8c8718ba31cc5c6892107ae37dc612877515762fe42e6838719910bfe1688cc8857b122c10c8e44853f068c280814b0436191a0fac04f11f2084c0fa88f9028e13da0facd8111f20a340a38491086605940e481f4851b25cc720835883df2b040f7427b999231741fb8dab0881093647c8b4f0fb6199a119c281050e1ff2023c433008e36344b0821b12ed08c64838a3f132a37f20c2c4331a7639040a3822b1b7a06144fa8dea845b176c2778486837b0f4c3de418b892a23a459c849880630d1c51a8031156a0a320bec367049a388a05ccd9102861002009c0130f8d02de53589b480cb225c29a401382fa004c47888ff014a353c47e85c9107e1bd408a8dfe8027004c68f4025809a311c1198d4e802723cc0d98aed11fe009469489070172004c08f80651206322c05b8025120e004c24788ff1b360954219811f11e2062c087cd4f1b22) (q (ReplayFast.packedGroup 6 0x332c09d84bb096e38540328cfd16f610ec095847103fa34a40b88caf09fe00fc60685250f7623fc219804d023e2e7420082d1029604346a086551aa6053462a8d3514ca025a0a6c341147e09ea09dc48f01c623f4011890306ba027465980130062042647c854d0d1e23fc219825508022a046ba82d112b6052c6f88d410e7a1ce432a865b09f60e0404783db021104ae2a4817b149504266aa81ad13b2081c4f640e3804602e6481835d091e1cdc05c88fe813b00c447c88f31c2900c668a8031008f35f447f40318046332c6458b4f14f6069c22f88f90fb623b40d08c03013a2bb4216847102e2242c02388ff16f632bc27f8a510212182c60685250f76004c01587d3120600c4616814d123a2a841b18cfd1a52029453580d91a6204ac10f823501c504ae62a8c5d18e621c46248b3918b6270c2a28c1b13c903665bd88f90fb62d3c09d409d808e00ac0098031014a19f42e488ff009e09f42028d8304fe0364045811513860bc2023c02b002600c46168d290342300c5a78a7b034e117c47c87db11da029452887d31916008c66588f315d619f42e4883f085a11c40b8890b11fe027413e840518aa33f407c810104da306c6758a6b1776245450985b1049a2edc69a891d15422dec3058c0d184604ac6538c25113900c60528023120600c425984b7008e23cc47f843318920b443638107059a32c20a6cc03181a14945bd88f90fb62d3c5288a7b155e04ee5e28b3900e104265358456808f00c42e48279043619f425b84b30046240c05288ff150a042420240318046240c01888f31966029447f82bd0f6a0a0408f8c4902122042018c8ff0b9220fc05286db086e26946aa8023120600c4659802b07d619f41ae81a111f2013c2028d8301fa0e1c045849d10fe0c641d3867511061a44023408f8866269a018c83f0b92008c48180a50db6355421b808f134a0d740528bb518920cac2478347020e00c2047c0a50db6068441f85c9005633f447f8437134a2d3c53d81a708be23e43ed88ed18062bac216847102e2242c33e80a5002635d420289cb01f204041368a6b19d61f3c27f8a7b085a294422b8b590f6a0a040528331068e35d45408023120615e460187db00261f4c59c80e10402214c4928c1b1a5204d2038ca6b0401018647c88c31555011e4e987508057345401188ff120624040308e4b11e600ac48088ff0046240c0308e4b11f2004c02384a111e61a3c2a689870cb601342198a3f1286058c14c404791fe008c481890100c2392c479804d08ee0d041ae8433147e011c2488c47132a0a74365828d011e07d40388dc5035e376c4c08e18808f23fc01189031202018472588f3128628fc023816b0ba604ea023c0231202018472588f311f21a3c009854d014a011a09dc433009a013c17340478682087c11a8046813b087c3ae86f480c323fc48080231206029410f804f1b761d74540833f096e01841748a310b6623cc1b6827f11b60f52030c8ff1202087c3ae809d04fe008c481806101c504ae47c87db169e2dec5e2826281c723cc6dd828705021d7402784331286038c20c86f502d6174c17340e391e6250c481835d08ee0d0433682b109e6038a04ec0231206240447f80a5150212dc6888c03067e1d746458ccb013a250c0d9857906ba34446018901014a2a045bd88f90fb629ec0d3845f169e23b468e84b70eba33f419f8a510682315c6458a6b046a36bc0618c1b05a611c43c68171049a182c27f898b181a16c4611812b185e30c430182cf1ae204cc09e815c8257329c62e83f71a52118c22c812b070e038a030c0a5120203e4039892b00c20bb2071c1871ba1027601189030af20d7466e8b7b11f21f6c53d81a708be2d3c4768d1d19fa240462b8ccb11e62bac33e85c9157210b42028b0108e20e1c07e80ff1a6e05c422c848110fe23646578d2909fe16c45488c970c16262c6068ce518ba025e6538a5a808f250c481835d08ee02ec5d38d99096a1b1c09e81630832196c21b84930789008e009834b008e008c47f809d1a26227c3bd883903fe1adc04b81cd0b12176c1dd80e31ad5015e2578b1c806f215c2e9882e804702941a5802300ae011c47f809d05121dec00988390f2e213441485dd0dca084c0278339006e0504119409d804623fc0238013158a240402b8213146236ec0b281410762198202bc057008e23e45668013013a045e04b88fe813b015c47f804f0696011c08b80230ef6344447e88390f2e18ec42a882911fa004c07288f9159a230c0b585dd080e057c27785370a96053418c86590ca61d145548b10812f045468888fd0db22ecc277853718a62ef202bc901043e029462b843b004606cc0098047013a12845808b09163a11c40b8890116f632bc04b88f91c2a2bb470e8c970c16153c2d888ff118609ac4d987cb0fb62d3c688897111fa015c49441178ef620d44278830813b240410f8a6b0876008c0d980c3163a11c40b88901014a294453d8c5711f21f6c5a7834b008e1dec47f80dd157a2fdc5bd878d16022bb4657860b1aba26d4558854f0a4a1eec15f809d00af0d2c023877b00262b140118901009e0e1455e823518ae23e44618cfd10721e5c4148c870c7605ac2ee8c5d02be25fc6398ceb1a5224845c68c1b096e12cc027804d120208d40528c57191634446dd8b0d18060a041208c25073e) (ReplayFast.packedGroup 6 0x34ac644849b15be180a222c2c30889080647f88f9157607a46a987cb10d60802276c27f15fe23d454f84ec89e32d3c47c8c0311fa110c64486a91ab9049e0938e2489df29ec20d8aff11ea26d4276c30514c2319a273ca5112950fc621386d4874f27fc1f883a689c336ac14f81c489ab287c3d5860c899b31a41858c6e899732241f88442898b106c57f88f511e62bac3fb8d3718cd12ee586819f9a5621bc0cf44b197660c8a257cbc5088505a62438168892b12640b4448b897205a2243c1f9097111e61ef84b888b7262414d4233961a08ca081c6c713b2040c556416b967205aa22bc9eb088908ce120823287232d9c1c8424998da2c342d78248888b2a8458681ba84c706bc0de857904c50dae1b5890688871f5c52043b7876e1c840c341bb979606ec1314439835e06f40ab8411095910de30887690c19098e0b183d704c5104609583d70af10fc656081e90b8d09265e58a2319e224e412483f087cb27fc64483e505860532202c30b076d0fde02b8a5c87e30f141dd84ac87d721ac1b485990ca10f9618582ea829b2a84586814c8467336c49c8157095a04ac0fac3d7046609220a6cbcb037605341eb81f48567215c15941f9887607e413f43df8836069c50d424999ee09220a6ccf502990f5e67a8248879b303c29243c599fa1fb20abccfd02ad058e67e8162877733f445e41878b0e061a1dcc5b1030d0ede2c3891c8047008c2c843ab992e16421d3cc3b0b550e8e61d8c5e85e30bc462d439188b623fa126c39104990c8e3bd8322847f08fc47c43a18e96252a11dc23b11f50e4602b861683e734242aa4121824212c20e0cb13162a070438941f183e607c2178c2f109bd0e2e24d8620870f2d4447c8c1306ce17b45e242e98d6a2a7c174436f98ee35721b5c70b0a41015e02b827e86b709546f643579206105420e42938526193a1a6cdd5173a05f21a5cc69061627aa119c57904650cfe6648bca864720e44194321984a23641f284e485e30bc4612431f84aa3752183c43b089611c40118591195e262c69a82930bbd0c160118b5886031a344e442ff978a1684327424d8d061fdc2d08aed04990bce55d863685e32b0463b42e996b21972173c77b006d0b4e2ee86d910510b3645a8df885870c2c69542bf8e6a1c6a15bcc6d0eea32220b5c47902d50ace31d896908690ac61b08b56855718743fa42a78e0a2e9214fc21b03d50a66028851e85272b040f48c76851b06e41f8427f88761dfa139c907117609ca13ec4b9151909ee506833284e71c143d9426d88a21932135c9071176187a131c15f0959095e00988fa849b01845d141f983f2112a124ccfd0f4d08fe5a886c105562db2119ccc9144508b66f08602842b241c4538e34840f029456742019a8227341e887e083f3281c70741f5825612b20e1cc6d1576322202bc42d140e015a0dec1bb0af106be66781ae83772b5c49941af95ae339a0cfcc731909061e638891e830b31c4642417b892a23b20b5c45f11d105a624a88e882c7349c49e415f9a4e23120abcd291279053669488c8825734a446240e38d261faa06cc7470ded019603288fa812f22dc480408f80420922038c6c911f1018601182c2806309cc4c1402b836e0dba012c99d11fd008e22584568027008c4818013004a241c0188061185a1e443698de512021c3c2038341005623fc01a808f11e601340d78033017605fc0b284ed147d00ae0098025120e0184369870f0f22379420388ff0046240c616890100e20a4c0478a6d0056025c0268901120605a4204821506b60d34705807305da0c7c1918077035a21ec0a64097978e36f2047cc2d120219f40ab89e7150101c60188e4b11e5018601580231206038a018c04700570094483801311f222ec015868f0a9a192c0188bdd0f221b4c6f28ab70c4e1c3c203836a8063004c01288f90056241c45d854d0d1e192c0188907117633f46e58819148a290c31382b28063004c01288f91606315c5bd843b0056241c160888b08e205c465781fd11761a3c59c8b430c16153c2d889f70046240c47f857919ba15043e589010682349c6458ccb183626746728c5d194e308c6068bc1180500ae009802511f22c0c480834118ae241c45d87db169e349c645802314f62944052802b17ba1e443698de5111e1c3c6e5840711fe013c19e8e17177a228c71b806111fa300c0ab8c1d137a209c4798aed16020a9c29a81c3183618ec42a81b31a6e325c5ac824d09fe16c45358867124a262c60688f91996004c11d80d90ea60c1c6928c25115100ae01189030af202945288a7b0026009447c8b0312020d0462b8d271916332c5158d47177a33f447f833d180600c402780a50046240c009867d0b920adc2978d830f4216a4015403195da2ce447c87db169e069c22f88ed085a11c4184890b1686093427f85b116f601c43058bc5181a2842015c2f3011d009601189030062025c095802b097623fc0ae88f3004a23f40fc8dbc82bb1724469402b8056004c0958c2d012e008c09dc903013623fa095c0231206025c071c17511fd025e0528013005600c404b88ff11f21a3c55b85491a9e23f40ff840716d2131a04ec67f107a210a04bc03111f21a3c009802b0a92025c47f811f015625d46634097891e038c60188fd0046240c2bc835d19ba02746598013006223e4347802b1916))) (q (q (ReplayFast.packedGroup 6 0x23fc12a8c99013223fc13a88fd050a095464c8a0d050e045404883fd07f21b84481883f12aa23cc0978045108a23ea022c8ff04aa23c4022409991fe28341438255018e04e41fe890307a225545124015893a22ec45c813d002a024447f801504ea23f424e88bb1172095464c8a0d050e04540c1813d11e200f41fe83f90dc2240c41f895511e604bc47d8845008b0f1c1de8093008a3652048c8ff04aa326450688f50866013c0a183bf008a100404c81a2808b23fc6328ba9008a0ad200ac183027a23c405288ff007a095470088f5002a012c36680a31b560ae431d84e911fa1fba00ac8f1014a0b9424e88bb11fe095464c809112aa240c44880151baa224409e88ff04aa00542e182bb15ba273a048ce0111ea060c01e80910c76345c0a74091827a22e447f88bb04aa12740a840158c7622ec70088f5030604f447880a511fe00f412a8015093a14cc4e78b99030e1fbc1f988fd012212a20c3c5d70b9e2a241724183827a127445d88b911fe095464c8427050a1b3458d815195ca0f1a09ec49d117622e447f8255193204f42138247050a1b3458d413d893a22e445d88ff04aa32640a880c791fe23d4219813d16c61d6c1df8099018d054647880a511fe00540c188b907a223c424e88bb11fe095464c803d02a22894159836112aa283405187ef1a2d060e481818301d6087c480856711ed060e478828882d3315c29240a38b82176405188f282a3127445d88ff04aa326401e8139141a345c0a8895507661b320a8c3d10af6053e3f78758807b22e445d88ff04aa306c00a8c6911e2337424e87a103ea1e143cf879d1206332c2bc88fb16f6322c21f88f515fe2a4c5d0868d0ba629ec0568a6b14a20f7c54f847902d2326401e83931bc238fc1e883ab169e28943f0857b195e13b405a813910e617dc6908e3316ca28341118ba314ea240462a86a3046d00f624e88b911761e840fa879f0f3a1e1421f8aff11ea29ac0b48a9314f611e44788a51153e0f7c47d85d30d1a2e8405688ff16f600f460d801509e60a6c45c88f1007a07d43cf879d093a22ec3d08785120610fc47a8a9311fe095464c8aff14d605a453d847914a22a7c1ef8ba1015a2dec60d8015029e05140c3414f91ea2a4c47f825511e233440a78151098628340e283330f6a0d1c0c184c0853710d40c3864503d616ca0c3cb4f103613b46578d211c66322c12a88f11732353c0dc860318060a6c0c3443f91fe095420081431b3a0bd211bc02508ad071621f81c506cd07d647f87a11172127452f814b048e00f4478879f0f3a205c411854709e607d405684e106ce011424241f591fe23ec4788ba1098e23d434b804f01421c3201ec8f11a2a14ac2ab8aff11ea2b0443a87a1117222ec47f825518360054478849d099a0fc41e380eb0c761e7c3ce89031bae2bb401e8237180623dc59c87db1116125424c8b7b152629ac1848d1d195e29ec030891503e913361e784cc8a5722ec47f849d0a56048c526452b822a155c47a87a111fe095424e82bb0a5618ec02887851042240c1e78a9b0bee1a3447d45578f4222e424e8643099b1e144814163899a09040b141f59916061a0b1ccdb1272058c0fa84ac86972e8c0c3cccb12062edc63482f913fe061c550834b0a5d118647d8630869b23c412a819d084e0dcc3ad41e78ebe1d84306417d95da018200ac8ff11f6005445d88b911e21d7443b85c304aa12742e48951014a1ed46a7846111fa20fc32f834c8227095c55c88f4802b22e445d825510da21dc4e788f10eba170c43c849d11e623dc68a825711f623d42e9868d13322dfc66387ef0cea134c4288557002a18ec47888fb04ae23d43468d1504aa0bd4045835d19660b441598b9d02fa0f2c0a581e7070214fc43586250e5e2a0425b8112802b240c1488b8b0262005453a83330db20d9412c87288b8722ec24e8d9a85e330940f482f083a702945d38903083a11dc2db412183a603fc07e8903018a29a459481208b7723ec2e9840f16fe14f456545b7846a37ca2dac41b00ca29ea2d5cde11b31166660d8024802723ec00988f512be35bc2cc429399120a4c520434b961a070e1a581c286df2d3c47c8c8914822b040f4836e88af363c22b414d85d634ac0a644cb96f629ac183424d9a6e093417c84ca8b430ab42d9459984362c9a265cc8909962b040f4866e83870be463481c28b0723ec00988f512bd159e4838903107203ac3c286b70db21b5c1b58566895f325425742e594ea2402171cc8f0197110c61a8c888193240c06480cb05ca0b8c086893e83b7363c69a81da853323d442b8375053229222bec5b5120113563f382d087db17dc40483ec849324042be84d4830b240442986a318d2061412441f582be07d22bec76f0c21159e35c8b2f06c9148e50584d48773294453d8aff09de2e8c4c583b91542148c29745359b1e262c0edcaa113d614d20e1c1c303b606122a0caa10a6b2c34297ccdd0af206ea292cd350889131639d8c6880c301845d142b7822a05620b3cb5111f22bfc4798aeb098a34dc0b3406194a201820c2cc6918aa24044f58185056e3242146cc8914822b0414641c398aa262c17c8c55120227ac0c281c30d45148e58689eb030a28a418a8c6d03723574221451d82622bda222c4051912111227ecadf0f0513de2bc8cdd13160bac55081bb161a) (ReplayFast.packedGroup 6 0x4c47d88f100060d04480889511ea174c3c58a9911fe2dfc47e828f013a00bc0218acb010e1fe447e88fb0ba62a643f788511202010c2b58573174a17fc29e85d507321b7436f86e08027021c3fc88fd11f6024447a8beb005e12444788003051e0d04480809d112a010c19d83471b9e174c5bf88ff040e2e94009808711e2000c47f87f911fa23ec04888f517d600bc1038491068e373c3d0878512062b7c011821b164e13f41b38431083e18840448313172d008e04387f911fa23ec04888f517d61e14481857914d6332c47880030682240447f802f174a1f4c0218895141e300c5bd8aff14f60f7c2458d1d08f229442488c55051e33742e98c1b1916257c33a88f315da008c65784ff176e0c1c1758aa112622ce4126819f161a2f2c1eb83bb095a0f146788a230b5e22d4310808912ca018c2be8b4b16a21834312839080271fbc31d85ff0e621754481823d06ba2b7c71084fd09e6004c5938bfb0b6623cc10b8d05027a2c141e382ad0f71018e043878512061e843fc88fd11f6024447a8beb174a23c4103834112022254021833b068e0a3c6e7808912ca025c5a585d515f201d411e837500da28f41ac88db12a610c4081402f810e23c400183411202225462a87f911fa0a3c47d809111ea2fac66e8aff183623fc6018b7b191623e45a780151742044c34687db1116060c0bd89c902d229ac4798aed0972206c54c8d1d1206332c6578a7b0af213fc5db8a51060e0c145d182f9076e13c4550819f030a24c45868abb143e2f2c6ae83d7184a0eec45a84ad167e0f12001c8fb1b9e23fc0018333022a00bc03588450f3a23ec04888f50ba623e434686750416373c1998291120623c408988f319662e8400a835d022a064431d895908620abc422879f00c62a6c1ea8681142e03d2035c7f9005e23e404388fb11e2044c001809111ea174c346867509a623cc47e8beb11fe373c199829112060b44105808711f6024447a87f911fa174c6e783330522240c1ae8287050206440c38beb16fe23c41e883cf09e6033434080750d8e16dc037805b12020d6407a8043112a0144156872b077a0bdc2ff83e680c702445a08c9e805f021c47d809111ea1fe447e88ff0ba6373c00183330522240c1ae8287050206445f588f1040e2654017808711f6024447a87f911fa23fc2e98dcf00060ccc148890306ba06445f58adf11e219f44798cb300c610c420f82af05fa16cc20c810d09e60484512406391fe2b7c10382811c4201e427e84f3055a01f407a402f8cea086c346806b09fa1b1c3b388db01062832001cdcf032200bc47f8255010e23ec04888f50ff223f42e9813112060d74001878b15321fbc31d8de70d262fac6e788f1077a01e40a588f9089204e402ac08b0dcd00be47d8087012223d42e9878b1532379c34987f911fa2a4c0178dcf1c6d00be075890300c6124404888f515260dfc6e788ff0346021c47d809111ea1fe447e835d15260dfc2e988f10f162a643f7885110b618ec6f3869309a6157c2bb8beb1b9e2dfc47f802f11f623fc340802900aa063e12a82b4805f13f4017828104a22cac0c741a384aa2ebc13d419188b20cc203cc8ff11f60ef40a2802f09fa1a0401480550569018e04888f511f20054424859f054900be47d820b00c600bc4ca820b11f6018c017807906b1063e1de89010296010c25385bb17561dbc396418788aa0cc20c1c0150b2505b6478863b108a0fcc3f782b682d322443c2859282b328cc57f8b7b1c3a116a0a8c0fb158d00b60b6802c829f06440c7820e827b2e4436341039a1e040a09cc01504e1015e53d8a5100ad042e65b86d91bad039e0f380e70eca1842073c1e7086d031e2198e208147212c41f88fd04ea056204cc907002a207a049c8fb11e223dc00cc0990f422dec645805311ea1a3457f8de1002a174c5d087910f0a1e743cf8a93157216d405286750476134c5358903199629ec4da80dd11e62bb425c8dad06ae0f4452883ab1806177c65784ff18360be404987a10f0a1e441ab8c031b5a014c47a85d31a2a107420c8c1b05f21c0448183d1003200741f78ccb19ba02943cf879d19161a3400a81930db208741068bf30c76214442d80a312060f441ab8d1500a623d43468015150211dc6fd8459127e289411e814b04da1bb2051c52d0726052c09f864d085219643e583ed0e8a05a2049c40f06fa097412d80a31502374423184590126042a051c701003200741f78cdd07261ecc24b862718ae26142928ba505e613da049c0931449026602988f50146026468a805311ea1d745f585d306ba1fbc1e8863b0d3d028e481868d0ba60ff46638a74813334545bd8c8b00a62bfc47a8de1003a006400a8ab90df21d5c40f8aed0b6a315c4818ccb111e223425c83ef0132064c0db8577014a174453d8bbb047629ac52888a3067a0eac06e85df17d632d46018caf0a9e337460d885b0e02262c17c84e50889026602988f5157216d457f8de10ba600f625c80150eae332c48186f918ae2ae4576881f1a2a2dec645868d198e19d43178e1d167221241d5845b03f609ac657854f18d20c2c0ce833d17d600f2048c25711e1014e478825711ed0116029805512ad00f66018534802b22ec0228015093a23fc12a82f501ce119431d84851c0223d401e814f008a23c45e688fc808b127445d88b9007a)) (q (ReplayFast.packedGroup 6 0x215c2e9868d0b4a21cc4fd80031a2e027447f835d098e19d437a823b0556097412c883704b6123c0ac81dd0272081c017847f0e56036418d8ad082b3345c4f789870ede21ac31386b10ebe1cca07dc8fb0ba6154c2b0855f1a2e000c4818131113e1b3c59a8c4281bb1c5439187b281971c6439287b280f324046798b7b15fa38d410a8273052201e400688848127240c66585790299023e048807395fe062a032c579041d00f60488aff02262bb470e403796f6024457f82e911e9003604888f514160032014c8fb012223d447c80150601006e47d809115fe23d44788e1d136a2bb42df8c42801b240404888f51a2e09243b88188800723fc00d890300062bac50088f311e2315c4808c8b11ee2ce411e80911a2e23d457f8e2b107e2dec3fb85c1157208fc12b8c1b11f22d44657800d058205640ad8e1d14f600946a18a6b192a29443ee80ca801b024447a8ab911f228fc0d1800d1329006e00788fb0006240447b88f30b9220ec47885eb0cfa19d42f7821f1055000e001800f91ea014a001c8f1014a000c48088f11501000e47b801b120223ec01b88f90d1a2d3c0148d1710720b9c66e8c1b11fe174c098800f19922dec4788c5701221f6c60a811300422bfc6458a6b198e310c57682b90416121c53d80dd1036294411a8ba7067a32bc2768441180638cc5db8ba313160be401e8003045a357201bc8f1014a006c014890111f6345c41c82e7092223fc2e98131096e12cc47880370f421e24621821f1b7628c441588db028a18ec1ea85a1077900de01489011a2e0c145c5400f80362404478803700ca003c51888fe80cb006c48088ff147e00dc4ca81a2806f006c5bd823d167223c4014803700a623dc47a8a6b04fe0c246578d17120223ec12b8c1b11fe174c0988c8b15fe337462b88f9169e1f6c3468c150226151c4ea8cc715da29ec5dd8ba314a208d419e83a11a8600946018bc505f20a34178840505860b3411940378052345c47d877b1072014c47a80368053240c00d890111f623dc04888f50ba600a447c8021041623c40528ba7046a087c1ae81d30d8e106441586f511fe18ec168403d98ae240422187d70586101458682fc8053006c480890306ba23fc23b88f11b6a37440e481868043024457188f4801b003c00688f11ba223fa00dc8f716f608f459c8045061232bc0fd88f1012223d401e8ab914d61f6c00d8a7b02fa153c68b88fb03ea0a944818579199600a45608dcf19ba315c48088ff18360cf46a18c8b060d006e47b88fb012223d401e82a512062e8400a80290042006c48088f10682048459089ba808b024420d82b9058229ea01ec8f911ee00a400f80210036373c48088f10682345c47d809111ea07d42e988ff011e2b144818331007a1e8401180831c42371c6218181083e11ec23e8a69170e2ef201ec029120223dc0478ac51206008400d88f1068229b44dd402991ee23ec04888f50ba62bfc4788901012615dc05d878b0582019409088ff00520a9401e8903037201cc18982ec8053024c07d8d1711ee23ec04888f50ba61e2c09087ef0c7623fc6f388f10176373c48083410d020114014818e81f723dc16088fb00ca2dec11e8b391a2e024447a825718360c246578aff15da38746458dcf120223c41a081f518ae23e45a88c1313aa2e8c0128d4301962f142d58c948197337462b89010512323c161840501962c345628162812723dc6e7890111e20d0404888f511f6174c04980fb0d0219d410d868d087a23e2049c16911e224046e783411b32024c47f416991f22d4447b8c1311ee2dec11e8b39012229ec20d8309195e07ec4ea8ba30a9e345c47d88f50ba623c4480821f02d229440fa8c5714d6252c5e283cd0b32063447b8b7b167202444788a5114f6252c5e2841b13aa2e8c60d8c8e831b322c065cccb1206315c48080cb03190c4e478834111fe02940678a2d01263042183cc0305f2000a182c8f1022a29d217ec4d1041d0bde47a85d318650bce5bd8ba285cb10641fa86f50496251a0c6c405058615020c4c5231201053e0c68189029d0b8e68b841711e102763b8809c8593345c62988f0857302442da40dd81ba23c215bc3b911e1032606488f08007149400183e483a7074c47842018402345a0b6c42702d9098e2c188f083ef07dc13142b59442345a145c5bd11f100b6145802c8127024c48341678122059a156c3f709d904de0018136812f025c68b42a7881a345a152c0151be90a6e24680031c250a465078d168197032c47f428985c623fa089c11311e109ee1da8d1684db32cc478426b937e23c208cc8f10231095e18481fb0d85083e5e5815f9262083c1eb815f0959094659c88f70122093657f8494847b2ce447b8091046f2bfc24c415f82be000c095410b8216241a00cc019120d00f601e8906802b0054483414d80060532119c0030465083e001815683ef000c21c41f597d6241a0f3c2a7120d07164d6890682b7056c48341a3800637f20c8c4f5120d061e00182c8830b27cc48341838006026a0bdccc5120d05a60fb89068273000c5e441219532241a086ca89120d040e2ca890681d71e6c48340cd914a241a041c79d120d01f6385890680f322cc483406f9162241a035c709120d018e3c289068087224c483402f800614a2011c79f120d004e483870b1ad9000e47b87f90122) (ReplayFast.packedGroup 6 0xc3c18b803d0382353c22d8c0300922aec0f483eb118222bc1cb405b969e307c3e580cf18aa0d042aa8cc70176016a067c09111ea174c13f8693016a337464588ff11e2331c6a78b391806275406b409f94f6033c0d0809f034e106c23c8b4f183e07f46018c55049e1f2c65784ff183601245d18b3913a9035e17980488127011405a809115fe23d42e98487011a240c13f824f011e2dec6578d210d2609b466e8c8b17b623fc51488f111f22d44040816919d2053459c84b7198e3154187831713aa0b040e08d4f17462bb4601854f131638742578092819f005c03f80f9029e2a1c052814d042e0c3c18b813d09a9011647b8045000633cc68b80d711fe02d4046890311e203ec6e788f9010233a40718afd020238d46868b27029e1cec07c81d9042e1cac51280751736033a071c8ff1b36011604888f50ba62bfc02284b916f62f6c08c800319e6306c47f80b5011a04141c188f1093a126c50e89171c6a23e45a78029103601ac0118c8b0a8e029401e87cb195e353c5358a7b055a2454601834a81af306c47f80b5011a332c4818383000623c406b849d09361be447c8b4f0106008c64588f70122011408c8b0317b6373c089802911ea2bfc5bd8a930972206c6348aed0f9632bc53582351a9e245462a8c03056d035e47f80d701f623da06bc8ff01ae322c011808311e202344818c1b016a332c0828a29000623e45a8808102ea23dc67488f515fe011408c8dcf16f62a4c62a85d304fa29ac0718caf14f600dc4af86751c6603e40128aed0416359c1758c0315420be42978293097503ee0018b031b35035e00188f719e61c7a046cd17000602340318b17122e23fc38f408d811a1e2407d87871526003a046c83905a603ec02988f50ba604c432f88ff0f9a23dc2e9800301ae17d41ae84eb1729017e02f808d029b123c66140fb800603ec09cc89f11ed03ee09c8099091e23c4052807f01f224ac47a8003003a005c07d878911fe095466186e70aaa1d3c03388f70ba620e40018021012e082c5d984a281f704e404c848f11e2029407c807f125623d400188ff19861b9c3a785d311fe23c441c800305a60ff45de87310e0e03ec47b40998006018c58b80988273000c47c813911e2068453d81a711e2029407c807f1256106c05a8b7b0be62bfc13e8caf01e623e410b8bfb09362d4466e8a29003e007400b8c0309fe056c10488f7167223fc5ed823513aa1de412a8cc3191631545d1830f062e019c54181c7131629ac3f383d900da0e1c44d8443079633240a6415b91e2029403f80f901e623e410b8bfb016a126c49588f50ba6000c0acc6b7107223dc47f889f046a2e943bc8cc312ca0c3c18b8067012e033c251806d068e2ecc4b98a830fce03641e5869e8273018c58b853303ce23fa032c90319960192080c00315fa0244290854911ea15dc49b40fb8122147447a40d99206099c5ca40d7812203ec47a40b5805e003a038cb170025012e4ff83b680930be46448025029900be47888ff1a2600bc3bd8158805f23ec2e988ff11e22944029813916a22dec68888fd178e1e543c988f7188629ec20d802f02ce29ac01b402f91e204e447c88ff11f6174c68888fd178e1e543c98c430302086c0c488f1027223e40ad88ff1206215c47d85d3014a344447e8bc70f2a1e4c47b8c43030631540c086950d121f540be87c30fa22e9460d8c0305f2000c04e8101005e322455d8ceb09ca061c0f1825f11321ab2017c8ff027223e40ad88fb191623c40528d1111fa23dc2e98bc70f2a1e4c6218b39047a2dec0298a7b0836095c60d8c0310ae240c3ea81810306315457f827d195e1664244804b0436035c03880fd0d2a2e940018689013a01442fd80d919961f4c1758aa1159e0d745288b51033e2c340fb8b3d02d204dc1c584b7005e0c840e58995141a29ac024894b132100be47880ff01fa014c47d8bc70faa215c2e985fb11fe029409c88f90f2a1e4c6218acf02fa1b1c0ad8491174a0d7401781f10eee07b423f8b29016a025c303836717ce35ac172844c83130224543418799d615742724183946207240d1418191f623fc0ad88f11a2223f45e38857027223e42e98903014a1e543c988f718861f5460d8c0305f22dec0298aff14f6106c13e8caf176e2ce411e8257159e0d746458ccb14a22d4400181eb0bee21cc2d9822314d603f4101894b12be2f141d388f315da0edc13682f115420e8c0cf8b0d03ee2cf40b4838b18aa12dc16c84771b4d05f607c8b27053e16ca0b4c18311fd056e47d81f51a2d04e60018bed0ff223f409c88f7012223ec2e982f7055608745d04159978e23ea09cc8ff11e223ec2e98d1111fa04e43bd87f4827323fc0ad8055120623dc47f88f110ae16940ad88fb0ba61a3468888fd03d602940e781cd000602444fd813915a2131c621825d040e0c6c0ac413991f61a342e9809113f6000c29b88ff11e2169468888fd04e214fc45f886b0d6205a447d85d30326045409c81cf039a151a0b4cbbd1b76131c33a834504ba189c35e415b91fe215c001870702b61984001816391e22ef447b85370591056e02989030a96000c38388c311fe169442b88f10ff223f405288fb0ba61a342ac81eb13f621cc328827709f2056647d85d3039e07344cc835d152609640ee81e519aa00ba09cc8f1014a23ec04882f700a2)))) (q (q (q (ReplayFast.packedGroup 6 0x345c5a88083062a294401b854f011a2bb40858c1b19a2350c0308096811b2dec00180811a2e0c540468c8b0006131407381690c9e0f32046c72b0a6e023c1ba8359045e26a203ec8f304f6028c15a829119a1006e00c808903e500564788019191602d401e82070006012c48186c7199605740078a7b034e29ac02b847114a223dc59c80911a2e046404080df098e03ec00a803316150056686808d11ea2bfc5bd8083093a00543f0801b12be32bc5128adf09fa2d4415683a111e62bb40a283670c0618ec32e82ff062a2d042a783cd06fa14dc03e8dd111e101f662a872b00c313140b4404b803205740bd88f6809300640b68e20808b006424d82550e2d00a603088f08043000c4ff804b19122a840228b0d02bd006647b88f114d601245768b4f140205ac5bd844b08e2206c6578d2111e623ec64588f9002a024468b88ff0fb623d434681810a9e006447888fb11f200a4480809111ea1a340ce85d3198d00660018dcf013200f405a817d08c2035c2e98903199603ec05d80cd019e0aa4634802106ea08346a7820b180601f462a8019075a03740658a3f174e35143748841048901f601982b6805323c4052819d11e223fc0528285065623ec47c809111ea1a3400a89fd01f604dc03e806b1372131c0c18029032a0a2c1348563085233ec2b2402991e223ec04888f511f2005407d806b0d1a01f44dc84c7030602945df83451a7e1e8447f80291a2e0334154820d02a2056c47c4151884e06141c185390cae10a44c2814b011609842968151054e370a0c2cbe1101a1baa0c1c8f90d1a00545b4856f051506060248aed08962dec01f404991f201220bec023017502660198098820300cc0804071806601c2009c0330025037601980dc819700cc065417b80660c72011c033004505d60198afa810700cc0414029806600a203cc03300f1042e019810a803300cc00c4015806600520b4c03303b5059e019836a82bf00cc0dd415d8066079a0adc03317d9053e0198214827b00cc4124137806638d2098c0330389049e0198756824300cc56a402b806600aa089c033133d04360198190820b00cc0c240fb8066125a075c0331ac9038e019817a81bf00cc29040d980662f7206bc0331605033e0198120819b00cc08640c9806603aa05dc0330df102de01980cc811f00cc49b4081806633ca03ec03300f901be019806e80d700cc03540638066018a032c033162d010e019804280c310646dc829680b702dc4784045833e0b0c480403391fe23c468888f70122020413f805b12062dec59c8d4d00ca315423b88f116f623dc040809100c2021c47c827f167235340328c55068223ec02d8903026e123c47a868f06ba003c01e8003053609e466388f3008a0c1401986c71c1615ec64940659836300c17c8b7b11ee02040488aff00c2021c47c848702e232bc5db808f1a3a13fc47a88fb0d1e02d402d890306ba332c66e8c8b0006262c1db8aa100ca027e58681c3033e34e4049c2011911018604088ff11e2029447c808711f602d402d890306ba003c01e806118aa0d0423b821f11ee044c01088f304162e9c25a8dc7083220ac31d8b9c80c323dc5bd8c0301022d3c53d81a702d634744788a5111f2306c02d8ccb010e02d466e8c8b000602443ed811311ea2bfc20d88f315da11e41278a6b195e13bc27f8bb71746132c17c83b706de2a840cf80608103021c47d80b500b6240c1ae800f11fe00f447884911bf623dc04086c70f060d9c512863b083e10c40a581370126024447a88fb0d261e2c2b8409381120e2c0a78c9a811b024413f8308810323dc47888ff040e02041608aec8103306c6018b7b010e23ec05a805b120608f447b809115fe378c21d8e0f049e32bc5db88f111fe37ec1288d1d007a180c48a8b391996337464580031c3a116c17c804b13fe2a840328b0d033e32240c18c5480c32c34032403796a200da02fc3c70eb6049c15d405b91fa23dc02d88fb010e23dc04888f50ba62bfc5bd8c0304a2347411e8b39183623f405a848f19ba322c01e800311e223e45a781710fb61a3460a8caf09fe2edc08981310042331c5498a6b11e62bb41058a7b00c2139c52882f9074e2f141db82f10746067c586823304822cf462a8305174e037c4d184410af6057c363833e80b723ec043809111ea174c001889f016a123c47f86b7107200f4478813100be016c3d0835d06f20ddc135834907fa0b4c13780d9085629d419381d705c60afc5d2405b812223d42e982550c7615ec21a875b0296016c5ca8c4280bf23ec043809111ea174c001889f107223fc47887ef10561e245d98ba50112087c4b2809680b7081c493838a801f174c007404591f6024447a85d30042082c064403d807a011402d88f31b9e23c447c8b27043636cc47a895f11ed016e01e88f30093044c47b4045807a23cc0ae403d91ee01140468ccb120628a41c188f1012223fc5ed88f515fe02d45bd8c8b19ba09b402f85790f9a027c02288ff0f9a095404689030af2123c04888f50ba62dec57f8bdb011e332c5148383003a005c478869304fe121c1278caf1a42306c719805b008a345c05a809115fe23d42e98487011a240c13f824f011e2dec6578d21070623fc3e680931c66306c2a686930af209b466e8c8b000602746658a2911e202040b48ce9029a2ce425b8cc718aa) (ReplayFast.packedGroup 6 0x4fa09bc419027d02066418c5d161a31b412085af010100e647e8039026d02ee24780bb06b1051641c877b027f263c416413d91e20fec298406f80de240a09bc8fd06860a52098c8ab1225018e16f806280df271403741018296275a063c47f113e0e72040cbe309b602040638100824f2f8c0404083988a2f8c041412597c6031a091c90708e6120c2374121874a0ea42374063920e11bc4a78062821723d428a86150215047620c8176807b20fc01e411b814a0cba076c08b01d9046642b877b1059044e01d80390ddd04362128cce8217174c3498064820b12f4468846e81e3013c078410391f228644be8a148203332466740cb87c60f8406540e78a2e039a07dc8f9115a196432440f59206163c35b87b113421aea075c8571472170430040e791ea1a6c20540e38616240435186130c1e1efa035c06b11f5035e0e880d681bf274447e40dd8d6e20e437440cd91e6240c06689230b961b3a06cc0cd1205035e0e68195006d03461508c2e819f244421181b10a0103362c7883b0d75032e402838106cd032653480f4810303243f480808193240c3f48ce7127629fc4ed40838fd221745018c3f189e30e404140c78fd2282205dc25305e902de25e80b5920e028e46888fa813b23f4283844705ae1baa04cc907091e15fa009c0131205025e48188fd0d661bc41aa87b0812309641068364806f0d9430e85a3006d023e45d88c708dd023647b86550b1a1c9a041cc4d13bd01f603e86f08103339c49d89db146d01f64bc86ee80f316343f987b08097077c0ea8225009501be48188390ef601ba038c9010d6e227c35e406f920626c44db406b8cfa010a034c36513720c0a009c58d100e1ec2007c013001e2202032c5f911e9018e234890680c319dc47d405f8e0a00d601a890680b7235c2874057907220b2029c35d07a60f02025c8f50bf201241218368809323d42fb80070bf1011647a869b0b3e17da021c8fb0b7e19da01ec5c1105900de1bf85850b8a160201ac49108cd00ce1a1832c806314ec47880d109e500be4778518805b23ac286400b8b3617f2004c00b11ce0022015c00b11ca0022014c00b11c60022013c00b11c20022011c8dd00150086434800a80371a7400540078b5a001a00cc4ab001100561a88008800304940004013823a0002007c11b000100360348000800b009c000400391fe23dc00c88f1001a240c03180050006081c02988f50aa60b0405688f3033a00b400d8900800b014c47a800d1206018c00188fb07fa0014071831e800b23c402988f5001a240c03188fb07fa174c00188fd06860b140148b8117bd000e006890300c6000c00988f6800700640028003002a0034481806300a623d447d85d31a2e20e45c0849b04aa0ff41958d9b07fe017a001c019001a240c031805311ea23ec2e980051a2e20e45c083fd04aa0aec0018131093600f45c983bf027e2b745264003800a0954480800f0005001647888fb000a014c47a802f00422404015819d147602b405583ff1c7a00c401188fc80570dfc68b802391f60014006890300a623d419186d71525008668b800d120623ec038805311ea12c42a888f68037006447d800d12060194002805311ea044c09381670aee00ac24e81050242052c1bf855106e20d6a00ac8f100320dcc12a849b048e31941f840138086044a007c0190b4e126c1a6400d91f60064006817300a623d400285d31a2e003c31d87ef0029003e00c800d093609540b9803d00261b1c00d800f008a13f41b3835f06b60a1c15d81231269006e00c82b0802723c400c8035001e00340b9805311ea174c12a849b0026014c47a85d3000a005601180831885004e3f7863b056637540a28ca8801f00640068173000a040447b400d91f623dc478805311ea00bc0068901000a1a4c0ce80ad08c100360ba800f001a23cc00a88f1003204f4040800500a623d4349802f050a1e2c42b80df0936379c6638577002601ac3da80cd0a3e100c1fd837f021a01442b685690532188c14187e318120d6200ac8f1000a014c47a869309a60204017800d11e6102468a828501b2215c06f8de7198e2dfc2bb801300de02dc03587b5019a147c6a78bbf002a00cc081401588060fec08680510a2a0d142f0861906d210bc3588178801b23dc002805311ea1a4c13140058032003400280151202057400c88f112060a14044896501922ef2006c01911ee0014006801591e20014052819c801b24040ae80eb02e500164788019040e000c01e815d000a315400a8019001a000c05a804b1206057456f849d01f623da00ac8f70102127c00d400d8032000c025890302ba0032002c0190006012c481815d000a003668688f6800b006400180b50096240c002849b15bd00164788019007a081c001815d11ee03ec24e801b11e200646458a6b00ae29ec0d38015016a00f4001804b1206081c1b380c711ea1a3436086031c422bfc47b8b7b195e057407d849d0102046468b8b5100b61a5431d800f0092020c12583ef19963374528800506fa3264085814f00f20a442a78aed183600346a1864f191e0082002c8f10032005405a803d0006012c481820706ce031c47a86950d1a388431d8aff001e012400286030d8e332c0ae8a6b1a2e020407d809d093a28940a28a0d00fa23c400c8c8b00ae29ec0d386c116f632bc00180810232)) (q (ReplayFast.packedGroup 6 0xb6c62a8057091e11bc16d8c551916300c5a78a011a3602cc47c88f70fb623b459c8b4716ba2dcc485842719fa34a447e863b16122dec2298caf0f462a5c58f8c27168624344f88c6b181a23c40808bb5194230bc3b98145138a00e202bc903199615e423a85b916f6114c58e8caf0f462d0c54b85e313e2309c6468c6b121a321c607879914f216c46318c5d010631c46368cdd1242259c4fd8aa1161a1a8c0864049806221f405a40398d460202018c8fb11e6028c4838049097a00e4478803111ed012e5d980568073240c1ae84770afe0ea449f403191a20124481813d006223cc01c841511fa23fc62a8c8b1806104c0a987d319fa12f460d8045920618ec1ae88f50ba623e43468c1f009610c457f8ccb15da23cc0508045014a02c2025c8f91862034c1638b7d009621ac1c18545011102c647a88f90d1a174c481835d075e270c4f0893f0116014423980c881432bfc47a88f9094215340228c3101a60b1c5be804b10d60e0c044c9cd0a7e1b1c3f04045969e280468d80b311f21f6c4768d2916122dec2298d1d0f46245458f85b116922d745b98caf152e309c61e8c61123a2a840928ad7161a320c6398c5d194e2ce46118b4302b500e647d8039097a0114650403991e600e447e806584ea23fa022c4bd0f6a23fc0448a0d01520df413a82af027a107c21888f5006223cc024890306ba23dc60f88f90ba632cc31d84bd14ce2a043b980b1008a03fc050404591ea1a340258515008a019411386ef0d562da403440b191ee02c427d4089827a00c44798049120618ec25e812f026623fc21882af12060d74479812f073a11dc47a88f7183e031c044828f1769022627d890306ba23cc097885907021b1c1ce80c506ba042c04480011a662342062c0c5014a2b6205dc19901da270a058c47f112a0482024c13d00910236105805280c7053c26e405391f61a34030404991fe12f40aa88fb11a20124029863b107204fc47c87a111e234cc2934053809223e4248815511f623444c784bd022a207447f8959086623d447b8063113e05742c48b950aa222240a5805280c72ecc1be8537011a0cac19a80b112e6018a046c9c1023623c2024c8ff097a00c40aa883911f6054431d813f11e223dc21988f50d1a1e243c3898f0d6e20e431d8d11070a01241c2889f0cd202341328bb4809302ec1b28bb5051e01220adcc0d0c15012613280490dd105460aa84bd022a23dc0ad853702a223c20adc6d90dae2bdc656415591e212f447e88ff02cd02066138c3d1232246c040415198a6046a040cc2318c2329c638808081ff03fc48140cb99da032c677414f8ab6132209bc15f11f500be028802e821b2b5c63f810c8267054c0aa8151120503fe07e80ff14d204cc59483e9127d0446289850482030a8c3da40bb8a96142a053cb7b18d501261028048806323ec0188071920e2342018c8fb11a22dd469488f10062240c47d8d1702d6123c25e846f0afe11fc47f88f311e200c448184bd099e345c0388a7b08422bb457f87a311f623d42e98a01014e23545998b39168e23a45a98b311686164448480a50af2332c0b5816e80e301c45ba408991e60e241c6867880e323c425e8d1711f605ac03888d1198101c647d88d115da280405388d516662ce45a388e911e623dc47d8d1711e200c425e831100e204445988b430b2224244f88b89097e136457f84530f4625ec47f8903091e15fc62a816b110234a447c87db169e23d434984cf194215e46658c690c7633f412a8a4d037e0bd45cc8c7b00b2342c2dc8c030bc62a5c4328887094a30346458d010f82138c0978b8f120a04dc42c407182d618ec4688cc1091e234434c403191f6345c478816b091e23dc479863b11a2227c41c86b700e200c4468816b091e05a425e846f071e022431d8839027e1e1c0a288f7091e0d3c36781008113123c0b588d1110223e45fe4031814a05a40a2813f0f1212f42bf888102ea14dc0a786cf089e2ed42818c9d0dd20994102839301120e4c10586650062190c0244089811a23e40e48c7c80e3345c41c88fb11a223c40b5848f11ee18ec0448d1711f62344478816b091e01c425e8cbc80e31adc41c88f7113e05ac247863b11f20d3c347814f097a32840a2813f0f121e1c3678b690a2201c429c817300c102260528169027e12f4237888102da02240e481cb09ae02ec16d83750d9e14dc0ad416d999212f431d883911ee02940b4813f0f12051466e8aed1402029c46a8b3316722d1c4748a7b08422d4c5988b430b22242452888d11a521adc44f8c6911e633f447c8b4f13e21f6c5c48a6b097e295426c8865110e1294583816d0a722334467844f19160e141988503138a31541328c0314fa163404687c10f6219ec40087be82db23dc25e80a5091e113c0b6417593822ed20b9c8390c5a1ec4402810191fe18ec2198101144901c647b80a5097a113c540807082db2c440388963149a23fa0a7c8390bb617745d9814e82d718ec3d0835d120620e409f8169994212f20b3c2750f69056e4e08330810729e45ff88ff18d2059c0418c01058e0b2c0ad8a7082cf31a425e8aa4821b0434093416186da2bd450689aa8267240c07e80ff026613ca037c89f00dd057e4c7806082bb20e435b85890f79046641c811882b71e9463b8cd682a321644b5839a826704cc0b0414f8d9e) (ReplayFast.packedGroup 6 0x1a3c47e86b71072227c0388d410c9601dc0678a4706d213e43c38789012e1c6c316816c811f02dc198407786ba1f841c7808e807f029447f811501b6005447c88d1034223f435b8839086601c405b88cd119e2a0419b8bb503ae0d1c4e286f114fa114401f87a100ee2a1407c821b12563504045814b092622041de80d101d101de1a38115034223f441c80db0d6e075c378801511fe02940388a81066e271453e803f0f4210cc4d2804f050223e446880d719d603a4440807709020c64167808b0aea32c4073892b1a8202f40a5886102aa28344fa824b025903a600a80db11fe068447e80a501a601c45408337022a271453e8a6b0876117c47c87db169e23b460180d70366030c58e847102e2242c3e784ff009a0a0421989a511a234a43e98cfd014e306c09a403f94d610ec22f88f90fb62d3c47681a11806035c0d980c3163a11c40b8890b002a034c03887cf09fe23fc1408b7b01b623f40528a81066e10cc4d288d11a521f4c67e8c1b007e33ac3e58a8504362a8a01fc135007d036e47f807112020d0405b81ee81af02140da8071097a035c0a3807111fe0dec00a807111e620ec33e858f0b92278c47f8085070a035c44f84330b1e029468888fd066e377c402871081af021447c838511fe10cc00a88f30cfa20ec2c785c913c6227c052807106620d0c47e83491c761adc31e86cf027a1ef41e9869e810b2404038808481a723fc3ae8070819f16340d287b081832dec30540bf823623e2044cccb120634a44838c5f18e6320c5868ad7024e333c212839f0132315200ac0150f8d01be5288a7b136a1d2a00ac01511a2052200ac8ff00de23c468988d1120e23fc00a84bd0136022403cc385120101be00a88f111a2241c47f88f90cfa02946a788fd107e01e448080d7119a12f40768ca100de1a3c0b680df0f261aac090856f130d01be47f8015014a2344483833106760d1c3da82870502353c47e807912020224624806f043202fa037c8ff002a029462488d1120e353c47e8079120202242d4806e817f10cc12a810a815f013c4838cb303c202bc078816113ea03f409180ce80f32a0425e40159a3e23fc4688907002a047c05f88d1120e005424788ff1b360954219811f11e2043c46888ff002a01e44788903113e241c12a848f05ea047c47e88390d6e088404040bf920223c41a08a67097901be483843304aa123c1ae8de90d8e0bd41e480590286340200ac01511e226cc47f88d1120e01e448184bd1a220e143da80a501da23f4480811500dd01e647888d1120e02fc47888ff11a2241c05288f300f2059425e80ff0dfd02fe4808085870a12f203cc8ff002a234448380e911e6005447888d1120e32cc05288ff009e27740f084bd0662355404288f301b603f405f80c102fe06c41868078810b03dc042848f02c203fc236846f024604bc04a81ad1b2a06a41ca803080f335dc17d401591a2241c25e801512020e14478401591fe1dac4688907097a233447f804f11f223cc47e810d11e20e143da8ca102de01e40528907009e005203cc903113e1adc41c80c9138a1dec03c80d30c76320409081510f8a0c62085c48f06ba1a9c08383c881c71bf408580e282df123c026821082db2da406f4127897a049a071c60901c504b6096836682d7240427c88b682d31b3c025413188e2093c3e74125919a233c228405d900a26da00ac8ff086626941ae86ff091e24bc12a8125149a0cc402e8475079200540834121827e04843784023804604c20afc0ab150101960a0833880670194019415d89ca32220adc6ad122504164688907091e04120aac3bf12da0f0a0a9c3290205054629c8261021a1032063c8f3108e141c063414f8676165a09ec90311e62dac06c81338a0e1b3a05dc4a1017504964a288ff08ca050c50641038206241a01dcb690075031e479867d018d048642a845082371a1c4f7410d868a2ed4478405d80fe0174495410b98f21d8c63d40dd81ba23f2081c995006903d605280fe818b114c23580f516f6031463540ff941a0caa077c04f01dd03d647884bd01ea072c0e48a0d11fd03d6052832a814f029c4ca80c481db020422740e787aa24aa06fc8fb0d1e04da064c2850191034e481877b13620da43598bac8193045413a814511f9031e2c785e4818b23dc59c8d4a80d323e42cf868d10d63502021c68d008500ee1b2851700d100b6478803b005902ee0cd80ba80f301e44814077893a22ec440405d80ee017417d40898112240a059c50701bd02c630285e8814302043c74089913e240c42380f480fb01f447e40839a462282040c4bd00e100c60188b7480af30f448c40498a7218d2022c0e711e900c605a84bd11fe00c43b54039993a217a018c8f7183600e447a88f911f61a3447f84270ba618ec08180310e0e23f405a873f0e7a273432586470b3e01143d0835d0096240a022c8ff084e23f4018870711ea23e42cf8bb3016a123c645899b0fa633f420f89590092300c47d846f153623c45da83850ee60d1c62a804508fe23f435b8839071e271438d83690c52025a01cc8ff12b202d42478c9900720de41bb8d588073322c31d88f511f223ec34688ff084e174c05a8959091e0bd40458a19173229346348c1b18062d3c5768a011a3602cc47b87db11da2ce45a38b5d16e6242c67e80491a522bfc58488f308de))) (q (q (ReplayFast.packedGroup 6 0x222c0988bb716f601cc68e8e3310ae1694003800f0ba6014c00d80c5119e02dc0168ccb1206322c4fd803f11fa233447f88f1012e002c02d81ff18d2015c550805118aa026202dc8ff016e23c43da803511f6174c0168903012e014c022800106ca008c1bf8623141a02ec02c86e680a331a417c8c8b1316070c58686e700be022c2d780fb02ba31b2022c0b7006a23ec00382f700a200b46658c8b16f61fe460180731a3a2bfc3ed868d183600fc4788045043a29ec0358a6b14a202941c281a7083623cc57680c503ba315409882f90a9e262c5a78bb7076e0dbc550819f161a017c59e8b3908ba01d201ac8f7005a240c05b808f091d00b63fc88fd0002215c3bd802c805f23c401a402d982a23ec2e9804a801f174c3468872800323fc42b88f111f6029400080c9016e0caa000c8ff0182015448188f711fe23c405f88fb0d1a174c00389fb091e00fc47f88f10b4a344447e88cd014a09c429f88bf015e21ac35880c311f61a342e9800713f60bdc47f88f11a2202940c9837d007e0454506802d11f6073c0e688f10abe02f405b804301be23cc047800f02261bc41058001023900b601780b70a36043402d817900fa00b2061c32b0979030647f8857007e1c1c06088fb019200fc0b140c1920623fc47888fb0ab202fe05b8096817702ec47c4039847200e2039c00700e5018e2bc8062817b001c47a88fb0d262da4035403f91e200fa05dc68d009901160db8193008900de01b8d16808f011c68b40338066345a02bc05711fd028e0b58d16800b09ac051800480df01bc68b40b9815a35d2057c4511a2d005600a8d1681432fc41de4063979624c405083d7015e018a059cb3911ee001c12640b1967223dc0038236815f028c09540838146020a032c0a300c90286051815680bf028c02f409d8146040a04cc0a30131026e0518de8812f028c04d408f814611b2007c0a3001d02260518996810b028c2374075978a0bc202ec0750945001e478800711f5015e02b8a7700b9020e1758d2b15422c344988bcb02ae0f5c095806380c602da040c4510ea101de03b804e80f31e843c28de880ef240429c874d0e3501be47985090c0a179c47985090161011647a88570089017e4818ccb00bd01964b98de880bf06bc0de815700c6104202bc057123501762c3891a808f011c4814015836e0052027c22900ed013647c83650b3e3502022c2d50089002e47a86a301c6002a023c8f301b204cc066404383ae023a01bc3371201009e01380be8067017448140238c3a202a002c00502a500560c980c6800f01c425e88d1000e008c09d4007814a005401f8037000e23fc47c854d0d1e261c2ce88c3156e15246a788fd03fe1b945d9840716d2144425e8cf909f22a046ba86b1026e1894313871a800f001c05488ff0a860202003c4bd091e00cc47e802312060d740038cb3002a00dc0844033804602e2003c015006e23e42a6868f007e008c48188f30cfa172425e80a511a200cc47e883f00860d7400388ff150210cc65086d1125e35d46f8847f13961cf427d400791e623e42c5865505de001c29f404391fa20fc47c854d0d1e15244678ab7130e1b945d988cd00f100ce05284bd006500de68a8047169e29ec0d3845f11f21f6c4768065180600dc576842d08e205c44858023120623fc479836319fa32cc00a805f009a315446880b7014a00fc3e98d5516f632bc27f8b39168603046248a6b00862c044e180bb01160f6c0778663020e0d742478197079100de0268c55169e29ec0d3845f11f21f6c4768065180600fc05b805f14d6030c3aa847102e2242c3e784ff0b6223fc0508cfd107e00540ff88c311a2029452887d31916008c66589030db635546ba87b505022dec01b8b01153e284c3058c0d131624745508b3901c201bc0218bc515d634c4057821b139a013c044407988a202ca027c7cb0105010e6658c8b0b62300c4c5891d154230340528331068e013c5288a7b120601bc5e28d3106ba2d3404482bd029e2a4426f40378cfa23e42ac89c30b4a010c34680370a8a087404e80ea80cb02dc030c3431769017e011890306ba02dc4688b4d014a23fc0278331057a10cc1a3814f07960b42026c0b7070900fe05b80788047008c08a8035816e1ed2011c8ff016e008c47e81668047017c47f8085009a029401a80d3028a233c466898f016e005401f80d7066e019401180b70065008e6ba86b71072039444f877b138a1bc44d88c2b0f7a0da455485890de61c6c5b4862d0c520184345802302b50196115821300ca03d202fc03500e2035c47f805e810b035c47f803500e2240402fc04d042628c46dd816502820ec4064404d810a00d447c8acd002a045c04288ff009e034c01a803f01ae029400a88f911861dec68888fd10721adc0a2863b10aa233402683190aea35043ef404d91fa19643298745024100fe3bd8835109e04fa01ac071097a234400a807101b623fc21981a111fa00fc06b80d50a9204a40268231132a1244236805f01ae01c401f88ff009a08c44ca89bf0069017e00a81a111fa036c03880d711fe00fc5408337009a08c44ca86b7107210cc44f833103ae271403b87a1053a017c009835280ef09bc523403f9c0223fc03884bd035600540d0803f01b623fc04788fd022a23e435b883903ae0d0419286f1066e04944e288f90a9a) (ReplayFast.packedGroup 5 0x1641c78033006e1b9a00bc04b02d21e8410280a0801f23dc00788f3002e240c3fc803f11fa1adc33e889f07ba011a00bc8f1016e018447b8071001e005c47980b7004600841ae883f11e2029446688cf0b920e0c01f800711fe23d4540868d00de09ec15a86b1020a123c12a807f176a3284086847f05ea0d4c577807d01461c0c057804c80470024478402191e2002447c401791e202dc47e8060801f23dc03888ff0f9a003c481835d0af2001c47a8b7b15fe01cc6658a29070609fc243824f195e348460d8e33002e003c00fc90311e2002405b4017983e1f2c00b8c55013202da00bc00704fe000466e8c8b11fe23c405b802f02ce026c14082871806029c005400f9a2e01c447f801f002e02dc01f80010f9a322c12a87890f0e2da43d08b7b091e3374514838311e2328403c80850f6a059c47b8b3901620a041438c03000e15242fa808911ea00ec2038813040a141c08888f902e21a4c60f85f71116031453e8caf0f96306c0a58a9b04ae1b441c7803119920b84007401f802e000401f86b7107223c405b88cf119a328409f863b11fe1f343da816705020a1c00f89c50de2008400e8d010156057c4f4807b132a053447b88f90e9e227c040868f0a9a175439e864a803b00441bc801c803f23c43da8287007e0d146ba8a67015209ac00ec065012a1b4200bc03f0272007c038848f11e2029407c807f125623d42e9803f0d6e20e400e801711fe344412a8cc30dce15543a780b7008632842ea871b01ba1c0c02e820b11ee30540488052803f01c447881a114f6069c47880a501f201fc495841b00022dec2f98aff04fa32bc07988f9042e2fec24d8b5119ba28a400f801d002e300c27f8023041223dc59c88ff17b608d44ea877904aa330c6458c5517460c3c18b80671506071c4c58a6b0fce0f6403683871136110c1e58cc90105008e47880a500fe03e407988f9042e2fec000849b125623d42e9803f02b1006e4818ccb00c5003e62a800a8003000447a800711ed002e17c8c89004a020a000c8f111fe344c00088fb0ba6046408a802e800323fc00088f911e2240c05f4009812e23fa000c0b511ee00d447d868d0ba62dec3fc8c0311fa000460d88ff0b4a215c01f88f1000e00b446689fb1916240c66580b7119e011430e800f015a2a0462a80970016328401e8aed018a222c59c80b1140204c412b898b05d62a8400d81ff00a2015401580290012009a00dc001008a23c447f80b7006a003c05c800711f61a342e989fb005a240c04b80ad150216941b2802306fe340402c86e713863504034873f0c5218ac16e400f8ff2300c60d803511f61a340358aed1402)) (q (ReplayFast.packedGroup 4 0xbe45bd88f70012001c57f800b010e23e42438171195e2edc0398d1d09fe23d447d868f00020014481835d19963374645803f13160edc550801b013d002e47d808711e202dc1c28c5514f6002447c8c1b00020014481835d199633746018c8b007e2dec47b8b390162001c0b888f5083632bc34682571a9a2edc17c898b076e2a8400d8b0d0386067c60f80928013007c002c8ff11fa095401f86b7107223c447b889f001602dc0178ca100120a041438005013a25cc0218a810f4201dc5d7400b807e02dc08688ff010e23ec0178287050223c447e80b71942233c5bd8c030166347447b80b102e232bc27f88f9000e2bfc01f889f119a306c000848f0d6e20e466e8c8b001e03744e286f1015e005c31d841f0862040409f8c2f0f4201e404281f9014e002c04388f9000e23d447888ff194220e447d813f091e1e840428079182a174c01f86b700220df40548059001a299c0b4814d068e00541068019011a29a401c400b9a020254512838f00263324351800b11ee227c67780cb0f520122005c00b18aa0e1200bc087007e23c447e88ff016e32844e280dd11f600bc1438281000e23d460a868d0ba6227c000848f04aa1adc41c801d1a0202ac0af837d002e204c010835d009e00dc0208a4c804300fc44f848f11fe095404d8085078e) (ReplayFast.packedGroup 1 0x191f601c447f88f11a2223dc003800904fe00144818b7b167235340008c5508ee23ec002890306ba0412000cc1b1806))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1, ReplayFast.get4 done.1 0] = [0x400080004004000000400001000000000000080488400000410000080000000, 0x800080004004000000400001000000000000080488400000410000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x400080004004000000400001000000000000080488400000410000080000000, 0x800080004004000000400001000000000000080488400000410000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004004000000400001000000000000080488400000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x400080004004000000400001000000000000080488400000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 103, 156, 178, 206, 218, 235, 250] 0x400080004004000000400001000000000000080488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004004000000400001000000000000080488400000410000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x800080004004000000400001000000000000080488400000410000080000000 (by simp)
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 103, 156, 178, 206, 218, 235, 251] 0x800080004004000000400001000000000000080488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
