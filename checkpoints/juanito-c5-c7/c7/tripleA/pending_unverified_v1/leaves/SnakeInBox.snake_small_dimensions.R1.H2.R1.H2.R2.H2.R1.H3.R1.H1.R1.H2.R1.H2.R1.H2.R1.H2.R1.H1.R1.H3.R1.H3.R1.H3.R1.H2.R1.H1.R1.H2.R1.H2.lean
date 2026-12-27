import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc3a869) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbf57723a)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x5b036)) (.fork (leaf 0x1b22644a819) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xecdd2254)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x2023e474879)) (.fork (leaf 0x15626c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd75a7248)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x19231444885)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xccd92242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3205c0a813)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf6de625a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc216424819) (leaf 0xdfdb836e)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb45612c0)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x133836)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 1 2 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc5d84306)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762744d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf1ddc3b6)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1a625c4a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdbdb024a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x106e06262)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18e25c47887) (leaf 0x128649490))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1422744c891) (leaf 0x152874))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xfb5ef25c)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x13225c49817) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe5dc4386)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x11c808)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x110619268)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 6 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f23a454869)) (.fork (leaf 0x1f21e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xc257d23c)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf3)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x10915f) (leaf 0xefdd8256)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd95ab354)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23745089d)) (.fork (leaf 0x16a2b452885) (leaf 0x18c711620))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1318b2)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x14621441803) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xd0599244)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf8dea3d2)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a25442815) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe25bd24e)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb7567236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x10d613424)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 5 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 18 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 11 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 9 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x114a27)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc958b240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11e21c07807)) (.fork (leaf 0x11519b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf4de2258)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12681c)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x10960b264)) (leaf 0x1c2374688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15222442809) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c629c528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12f82e)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f4788e1)) (.fork (leaf 0x1422644b895) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe95cb252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xbc5712e0)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f43c)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 7 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 25 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1f21e43b869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10113f) (leaf 0xc157b2f4)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xee5d5254)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd85a9350)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d232454889)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x102dfe260)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1111f5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xced96242)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf7de83ce)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023fc5f87f)) (.fork (leaf 0x13225442815) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe0dba372)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb65652c8)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x10c611420)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 1 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x102a03) (leaf 0x11de34466))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3205404805)) (.fork (leaf 0x17626c4581b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf3de0258)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141fb)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdcdb224a)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x119882)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1328b4)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x10d1f7)) (.fork (leaf 0x15226444885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd45a1246)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf21a42c849)) (.fork (leaf 0x1c23045089d) (leaf 0x153876))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xfc5f125c)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2644b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xbb56f2dc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13583a)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(prev h 3 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xc3d802fe)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762744d893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xf0dda3b2)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15e23c4380f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12589a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023fc608bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x105e04262)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12e8ac)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x114195) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe45c124e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb8d6a2d2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10e615428)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 26 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x12223c0880f)) (.fork (leaf 0x1ba2744d895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf5de4258)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a25449885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb636a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11a804)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x10a60d264)) (leaf 0x2023846c861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5246)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c62cc538a3) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfedf625e)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x42004)) (.fork (leaf 0x1b22844c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11d80a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x106a0b) (leaf 0x114621440)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 25 6 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x11662526c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xc057923a)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x60040)) (.fork (leaf 0x14226444819) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xed5d3254)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23a46c879)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd7da834e)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29446885)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcdd94242)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1322540c815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e73cc)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16a2644a885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb55632c4)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x10be10266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 11 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 26 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1e23bc7386f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc6d8630a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2a04c02803)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12c828)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1a625449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdc5b124a)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bf))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x107607262)) (leaf 0x3bc3806f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19222443885) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123896)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x19231c24847)) (.fork (leaf 0x1c22844e899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfbdf025c)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ae2644b887) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbad6e238)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x11161b268)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 24 7 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xc357f2fc)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x7f07e)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf05d93b0)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd9dac356)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca2b452885) (leaf 0x158900))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x105603262)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe3e47b877)) (.fork (leaf 0x18a2944a885) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10714b) (leaf 0xd159b244)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x15229c14827)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf95eb3d4)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3283505a09c12a24842014) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe35bf24e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb8569236)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x10de14426)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 18 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 11 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 74 [73, 78, 66, 90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023c468871)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xca58d240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf55e3258)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023f46e87d)) (.fork (leaf 0x13a2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xde5b524c)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb2d5e2ba)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x109e0c264)) (leaf 0x1c237450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1922a44c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfddf425e)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023f4708c1)) (.fork (leaf 0x13225c4a819) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x113e2043e)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 13 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23a4648a9)) (.fork (leaf 0xf21d434859) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11e88c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x6604c)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12b826)) (leaf 0x3a03c0700d119c33048050)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x19a2b446885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd8daa352)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1422744c895)) (.fork (leaf 0x16a2a452885) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x103e00260)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1181f5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x124641274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x122814)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x16e25c1b817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf85e93d0)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2744a885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12789e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x11b806)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x10ce12422)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x11e635468))) (.fork (.fork (leaf 0xca15422805) (leaf 0x120810)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11221404805)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdd5b324a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x108e0a264)) (leaf 0x1c237c68861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1141f7)) (.fork (leaf 0x13222442809) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xc21742884d)) (.fork (leaf 0x1c230450899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xfcdf225c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16e25c49817) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1298a2)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x112e1e26a)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc4581300)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762744d88b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xf15db3b4)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdb5af24a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x15229c51827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x106605262)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd259d338)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfadee25c)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x13225c49887) (leaf 0x143856))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe55c3250)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb9d6c2d6)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10f617268)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 18 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 2 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x15e23c1780f)) (.fork (leaf 0x1422744a88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12d82a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a2644a885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb3d60234)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x10ae0e264)) (leaf 0x1c234450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1f23d46c879)) (.fork (leaf 0x19623c4688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe218428811) (leaf 0x124818)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x13225444885)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xffdf825e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12a8a4)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbe57523a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x10a177) (leaf 0x114e22442)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 1 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d2394648a9)) (.fork (leaf 0xf21dc3a859) (leaf 0x1368bc))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xbfd7823a)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xecdd23a2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023e46c879)) (.fork (leaf 0x15a2744688b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd7da8248)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a25446885)) (.fork (leaf 0x15a29451885) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1015fb260)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xcd593242)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a624c29813)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf75e725a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc7d87f)) (.fork (leaf 0x13a2644a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe05b924c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4d622c2)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1338b6)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 4 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 1 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc6585308)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1201c02803)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf25dd3b8)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1a626c4a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdbdb035e)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2a453887) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x106e0640a)) (leaf 0x1fe37c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x18e29c47887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123816)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0xa213424845)) (.fork (leaf 0x1822844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfb5ef3dc)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2644b887) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11c888)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x110e1a268)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 18 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 12 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1f21e434859) (leaf 0x1378be))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1488e0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf05d9256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd9dac248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x202384608a1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x158880))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x104e02262)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x14a25444885) (leaf 0x125643274))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c628c31823)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf95eb25a)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142854))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1121cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb7d68236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x10de14266)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1e23bc68871)) (.fork (leaf 0x1fa1f43685d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc9d8c240)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb21240c809)) (.fork (leaf 0x1422744d88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf4de23c2)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb255d2b8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x10960b414)) (leaf 0x1c237468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19226448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xd55a3344)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12f8ae)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023f4788c1)) (.fork (leaf 0x13225c4a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe9dcc252)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x113e2026a)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 25 4 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23a454869)) (.fork (leaf 0x1f21e43b859) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10613f) (leaf 0x11e80c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x64048)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xeedd63aa)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd8daa248)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2a452825) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1035ff260)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1161f5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcf597242)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x13225c0c817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf85e925a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12781e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb6d662ca)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x10ce12266)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 1 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc8589310)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x9211404805)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf3de03be)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1161fb)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xdcdb2362)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb0559232)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x108609264)) (leaf 0x1c237c6e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x112a23)) (.fork (leaf 0x19226444885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1340)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822844c891) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xfc5f13e0)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ae2644b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x129822)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd70238)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1358ba)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 25 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc458123c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a26c4981b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf15db256)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdadae24a)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x105e04406)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd259d244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfa5ed25c)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x117195) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x128820)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb956b2d4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1348b8)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x139842))) (.fork (.fork (leaf 0x19216424845) (leaf 0xcbd90240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf5de43c6)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11a884)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x10a60d418)) (leaf 0x20238468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f23d474879)) (.fork (leaf 0x1922a444809) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xe218428849) (leaf 0xd65a5348)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1d638c35863)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xff5f725e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x4c018)) (.fork (leaf 0x1422644b819) (leaf 0x14685c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12a824)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d88a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x108177) (leaf 0x114e2226a)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(inc h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 19 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(prev h 25 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 10 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23c4748a9)) (.fork (leaf 0xf21dc34859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xc0d7a2f2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x43)) (.fork (leaf 0x1b22844c819) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeddd4254)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15a2744888d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd85a9248)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b23244c889)) (.fork (leaf 0x15a2a452885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd260)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xce595242)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf7de825a)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1aa2644a885) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5d642c6)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x10c611266)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 1 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc758730c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x10a20c02803)) (.fork (leaf 0x17626c4981b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf35df258)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10ea1b)) (.fork (leaf 0x1a62cc4a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b1360)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x119802)) (.fork (leaf 0x16e2a453827) (leaf 0x63e))) (.fork (.fork (leaf 0x10716f) (leaf 0x10760740c)) (leaf 0x1151df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1922a444887) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd3da0246)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xc216428849)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfbdf03de)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe75c7250)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xbb56f238)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x111e1c268)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 24 7 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xc3d8023c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2702e03c04005006)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf0dda256)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x11318d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x12581a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x15a29442825) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x105603404)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3105209411822042804) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe21a418829)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12e82c)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe3dc024e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb85692d0)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x10e615266)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 5 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11e22c0780b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf55e33c4)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13225449885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb355f2bc)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x109e0c416)) (leaf 0x1c236468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x2023e47b879)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c62ac538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xfe5f525e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x105177) (leaf 0x11462126a)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 19 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 25 5 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 22 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f23a464869)) (.fork (leaf 0x1f21e43a869) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc1d7c23c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x73)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x12b8a6)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15a2344280d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd95ab248)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c236450899)) (.fork (leaf 0x1ca2a452885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x131832)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x122894)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf8dea25a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1aa2744a885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe1dbc24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x11b886)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x10d613266)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x120890)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x9a11406805)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf45e13c0)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb155b2b4)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x108e0a412)) (leaf 0x1c23746c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1922a444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2342)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe21b42884d)) (.fork (leaf 0x1c230450891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xfcdf23e2)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe8dca252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xbc571238)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 25 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 16 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc4d82302)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xf1ddc256)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x340580a012223044010) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdb5af35c)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023f4708dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x106605408)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12e23c44887) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd2d9e244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x820fc1e83b)) (.fork (leaf 0x1c23045089f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfadee3da)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba56d2d8)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x10fe18268)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 2 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12d8aa)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdfdb824c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x10ae0e41a)) (leaf 0x20238450861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023e4748d9)) (.fork (leaf 0x19623c45883) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x124898)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x15229444885)) (.fork (leaf 0x15a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1005f925e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x5602c)) (.fork (leaf 0x13225444819) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xec5d1254)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbed7623a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x10c177) (leaf 0x11562326a)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 17 2 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36c451b4f519e9a3d445134f579e923d5a7a6cf491e9a28527a4cf491e3628027a4cf491e323d144f589ed13c2278c4e989bf137224b44dd4f579eae3d347a88f551e8e36c45578dad151e2ab454c8a97142a289c51b8a4714ba29dc52b8a59149a293c5228a35144a284c5058a0d01fa14dc47e4dad9eaa3d2478d8f4d1ea236c47a38e631b5a3d2c52d89eb14ea28045488a1514e2289c52b8a37148d3d567aa8f4714913d567aa8db114713d567a88f5514513d467a68f5114313d367a68f1b14053d367a48f4d13e13d2678c8f4913a93c664e68f19139d3d2e53f8f4b14f93d5e7ab8f471b623d547a88f1b1e9a2a4c54a8a7d14fe398c53a8dad14b6292451c8a291432280c4f78f4b93c224d44f14dad94fe29f45268945149d398e53f8a7d14c6252c5324f579eae3d447aa8f471b623c6c7a48a7914f6298c5328e63140628645148a391492296c52e8a4d149e291c51b8a27142a28046d689d513d627844f180dd09e623ea6d6c9cd1b5a273a731cf4d1e9227bc4f889e313aa398c4e74f579eae3d1c6d88f551ea23c6c7a68f491e8a297c5308a4d149228e45148a171432282c50189ef13e227844eb8021137226fa7a8cf1b1ea2281278dc9f91e3627ea7abcf471eae292a7a3ca3d1e4a28fa7abcdb11eae28ea6d8ca2d1e3a28ba7abcf551eae28aa7aacf551ea2286c50e8a0b140a27e46d889fa9eaf3d5c7aa8a1e9eaf3d5c7a38a089eaf3d5c7a589f69eaf3d5c7a789de9eaf3d5c7a989ca9eaf36946d189b69eab3d1c7a88a069e8f3d2c7a389f49e973d3c7a589dc9e9f3d4c7a789c89ea7368c6d089b49ea33d1c7a689f29e8f3d2c7a389da9e973d3c7a589c69e9f36846cf89b29e9b3d1c7a489d89e8f3d2c7a389c49e97367c6ce89b09e933d1c7a289c29e8f36746cd89ae9e8b366c6cc89ac9e833d046af4f439aba3d064878d5a9e6b3cd46234f3f9e6a311279ecf3518853cee79a8c409e733cd461f4f37987a3cd64838c3a9e6700244bd800a9e6300244bc800a9e5f00244bb800a9e5b00144ba80069e5700144b980069e5300144b880069e4f00244a9800a9e4b00144a180069e47000449f80029e43000449e80029e3f000449d80029e3b000449c80029e37000449b80029e33000449880029e2f244448489209e2b243c483891e9e272424488891c9e23241c487891a9e1f205c0054f0d902a002a785c81300153c263f4800a9e0f1f9c0054f058fca002a781c7e300153c063f0800a9dff1f7c0054efd8fba002a77dc7db00153be63eb800a9def1f540054ef58fa6002a779c7d100153bc63e7800a9ddf002c3e680089ddb002c3e580089dd7002c3e480089dd3002c3e380089dcf002c3e280089dcb002c3e180089dc71dd40034ee18ee6001a76fc771000d3b763b780069db71db40034ed98ed6001a76bc769000d3b563b380069da71cfc0034ed18e7a001a767c73b000d3b3639c80069d971cdc0034ec98e6a001a763c733000d3b1639880069d871cbc0034ec18e56001a75fc729000d3af639380069d771c940034eb98e46001a75bc721000d3ad638f80069d671c740034eb1800e1c6c0024eaf800e1c640024ead800e1c5c0024eab800e1c540024ea9800e1c4c0024ea7800e1c440024ea58de2000a751c6ef00053a8637680029d3f1bac0014e9d8dd2000a74dc6e700053a662bd800a9d2f15e40054e958aee002a749c57500153a462b9800a9d1f15c40054e8d8aaa000a745c55300053a262a880029d0f12cc0034e858962001a741c4af000d3a0625680069cff12ac0034e7d8952001a73dc4a7000d39e625280069cef128c0034e758942001a739c49d000539c6001849b000139be0018499000139b624080029cd711fc0014e6988fa000a733c4630005399623080029cc7117c0014e61870e002272fc385001139761c180089cb70e040044e5986fe002272bc37d001139561bd80089ca70de40044e5186ee0022727c375001139361aa80089c970d4c0044e4986a20022723c34f001139161a680089c870d2c0044e418692002271fc345001138f61a180089c770d040044e39867e002271bc33d001138d619d80089c670ce40044e3180120cdc0054e2f80120cd40054e2d80120ccc0054e2b80120cc40054e2980120cbc0054e2785be0012712c2dd0009388e16d80049c430b640024e1f85ae001270ec2d50009386e16980049c330b440024e17859e001270ac2a70009384e15280049c230a8c0024e0f85420012706c29f0009382e14e80049c130a6c0024e07852e0012702c2950009380e14980049c030a440024dff851e00126fec28d000937ee002828b000d37e60028289000d37de0028287000d37d60028285000d37ce0028283000d37c60028281000d37be13380009bdb05c40004deb82de00026f4c16d0001379e0b580009bcb05a40004de3822600226f0c1110011377e08780089bbb04340044ddb821600226ecc1090001375e08380009bab02640024dd3812e00126e8c0950009373e04980049b9b02440024dcb811e00126e4c08d0009371e04580049b8b02240024dc3810e00126e0c083000136fe04080009b7b000403f80029b77000403e80029b73000403d80029b6f000403c80029b6b000403b80029b6701940004db180c600026d7c061000136b601e80009b5700ec0004da98072) (ReplayFast.packedGroup 6 0x23ec86690b51282438a882c3e5082d440e0fd866512053f6e2848fdb08f2242a880c1f90402241487fc66b120143f647d80c3013e03aa87dc90503e2086287cc7470ea63c4a87bc1df120943d647988b6a1e70b8417c832aa1e303d482b8f109b5f243412e8daf04c943be096812f122d436686c88631201393612e890ca09723e4019904b1bbe393478a50ed858a244a875c13b1e2943a62a788fca1cf23ec23a875f0a11439615e8f10a1c702c478850e19132109c48a50df84be243286ed0d907ca436e4478912a1b33fdc1f689129b8b23e46e28dd1005d435e28988faa1ab37f486050d39202432c2fc818f120543464438912a19f1c0c48650cd91f6039449480e8a197070448050c99016201c863c417122543162c288fe9b8724046e48dc30381430e2c285e8a1832434113825ca17f243413790bd843a097285dc91503e20f947ec50b991fa15344c1854aa16f244c4028886a16b038c47d50b383e207ac0f989151206225c46b50b1922a225c33188e311ad42be11f890aa15b23f42a6898b0a9d42ae410881b1e2d42a60df8900a14f20a44168f16a14b145c28e8918a007166c80150a38906121c48c50a191fe12442f4509f8d2a115a84ec825103e3c5a84dc9010402423a804c179201142662f488fea12f23fc2ec85eaa12b244c41e88ed110d424e3b09091859a242a847c1bd1201423647c892f006223e2845c83d21131e4c45b507da0fa338283dd07b1a5d421e83e8ce2a10b41f46725083a0f634c2840c8fd0ef641fe28f854aa0fb33747958cdea0f734ac7988d2ca0f324040f881bca04f1764813506d920207c48365077920617d431d5035a06a33d283ad03519ed41ce81a8cf8a0e334141828d06a0df35241ce8d4aa0db0f940de4e33879a0f447199064a0d723f42a3854b1d8239dc78950699e563c42833cf2f068d41961ca83911e29418e331868aa0c31964481505f838a240282ec5e911fd416e121890aa0b324542228e57072a3c5282bc52101ee240a82ac9050ac61a12829c887111220e477f8f16a0a30f544ab83d0a09f09cc193504d920a15a447b8684a097090448550498bd223fa823c2bb055e3c42822c65f0d15410e15b82ad1e21410648288e9207f19a4345503d922a382470584489eff244c4778f7ea077169c09a8900a073158c34250378ef21e0c789503599e23cb467950338ada1a1272bc4451cae1122818c88d122540be3c388b6a05b1dfc3c78f12a05720ec3c6872ca053235448a50278ba63c5a812c88b1346221a811c75f0eca242c13d8322a04301b403389169c0f370c80c8e07064539267248f14a03f122c370501d8ea21d14789501b809a11c447c5019864a0c8c7098e171e2140161b49004a02f395472d83d2a02b0ca4809c96d06494046410882d06d6403e1e9896f079d4036766900b9cea3c4a804c8ff0b0a172a803c7991e25401613d83cea007169478b500189da18ea7ffc7f510023c5a7fec1eb03f63e327fdc95f04313fe622d88f89fef217442a890107e624527fac36b06da3fce23a85c69fe30bcc17788fd1fdf12444864fed8b26160478b4feb907a22fa7f4c8fb00923f9e05780e29fcb0f641ef88be9fc716242bf8f169fc31d743ad875701c601644854fdf889624527eec2b505563c427edc8fb009e017c47c84c50a113f6622489149faf1a144824fd59b2e369a7b2cf6519793f4e7b28cba9fa33d9465c4fcf9eca32da6d6cdad16fd3f366d68b7c9f9736b45bd4fc99b5a2de27e3cdad16ed3f166d68b749eaf3d5c5854f599eb22bda7e1cf5915e93f067ac8af29f7f3d645784fbd9eb22bba7a7cf4f15ad3eee7a78ad49f733d3c5694fb79e9e2b427dacf4f159d3d567aa8ac49f673d545614f519ea22a9a7d8cf5115493d367a68a6e9f5f3d345364f639ec6294a7d6cf6314a13d1e7a38a429f573d1c5204db19b6228ca7d4cdb114613d267a48a229ebb3d745084fa79eba283a78dcf1b13fd3e9678d89fc9e333c644e94fa39e3227427a2cf4513813e867a289be9f3f36644d54f9d922222927cdc91110cd3e6648888469f2f24243684f959222180a7c9c90f07e93e4648382529f1f23e40168923005d3e3634589049f17186c0e14f8988d211dc7c3c03711f13e162fa85f91f07070c4804f818b32168478b4f7f907a221a7bec91310a622227bdc1df12093de61918e09064d3dde47d80cf01520ac40744f75921223e4486822b0d453dce2ce85a91e2d3dc6485821d04de08fa7b7c90b0e021c2c4868f6d843a08fa7b5c78b116d3da644b88ba9ecf0e4c1cb8f149ecb32cc7918cb49b5b2dc47908b729eab3d445558f551b593d7e06880d312023c442778f291e253d467a68f511ebd3d567a88f5514ed3d367b18f4d14a93d467a68f5114b13d8e5268a4f1ec33d8447e84c309a223ec05988f89ec302e405688f9099223ea7afca7315162a347318a6c9e9b3d347a38a449e9b3d346d88a349e9b3d247a68a249e933d747a48a129ebb282c5068f5b9eb623f424988fe9eb701d447c848f11fd3d5e7ac8f5715f13d665758f2715d93d5e7ab8adb15d13d5e7a78f5715b13d3e5658f1f15993d5e7ab8f511eaa2b1c5648ab115663d3c52b8a771b5a2aa47a9ca9712a22a626d6cdad151d3d3e5598ab1149a25245274f559ea23d5452e4f519ea23d1c5234f519ea2)) (q (ReplayFast.packedGroup 6 0x4b2632d8902a58f18fc48052c58c7a2402961c63912014b062a488fc9f273fdc7c952bf9e5a1dda95ecf3310314aee793857c9ebf03147af52b99e621faa95bc6bf12154ad62238914a567113448a52b18d8a242a957cf2f0fb14ab607488fa9f373fdc7cd4f1d9e3a0212955c21912094aa620e8912a54f106c4895025a04a244a952c88b12254a8e2f888fea543152c47e529f8a8e23f294ec45d11f14a6e22c88f8a533039447d529781ce23ea94ac0eb11f54a4e28488faa523144447d528f820a23f2946c26112194a2e7948298a5130994486528784c62432942c50f11f54a0e01a88f8a50300b447c527f9e3a127a93ec6c3121549ee35e890aa4f31b0448552498d76242a785cf0b249149de47e878b24eb15a42a65273830a17fc4804e9792063a5474b865aa4e309cc1e6526f80b611b447d526d91f6031405080e8a4d71b84486526991f602bc933c04b01c549963828836a4c723b441e88b6a4c3200c3fb8f16a4bf23ec80d846f21fa23e292ec0c3019e3c4292dcf290e59496648582c91edb09c40258f6ca4af07ac0f8890324ab225c48a52539c2e387488e5251922624541f28fdf076a106a927c1eb03e2240c7b48914a49b244c925c3e523cd492678191caa1b3400c2e54ff79fee4362923c83f11da3daa922cf2102e5490e4788f6aa4830bbc91fc2730645434e2fa90d29e333c644f4523d9e32279a91dcb81170548e65c08b84a46f2e045c3523597b62f7a919cbdb17c148c65ed8bdca45f300c603522d98063022915cc03180946668cc8c16a453466460c5227a33230528cbd19719ad46568ca8cfea327464c6935191a32234da8c7d18f1a7d459e8b38d64a2bf457c6b6518ba31635fa912cb811711488e5c08b8aa4432f6c5f1521f97b62f9290ecbdb17cd486e6018c0aa433300c60652179806303a90ad1991835484e8cc8c1ca423465c66c520fa32e336a906d1951a01482e8ca8d02a413464c6945207a32234e2902d18f1a81480e5c08b8ca403466460f51ffa31636027accf59161147f68b38d66a3f7457c6b74f579eae2c8a8fcc5dd0baa3c5a8fbd139060a236a8fac117023e3c528f9c27306593fde1f38ff7122547c61d083a31e2947be34e87d8a3db016402d86baa3d709fc19151e98b1a23e28f3c4191225479647d846f08f623e48f1c0a7216947862e48e8f0b8d477e20a8912a3bb1d8c16388faa3b7201c2e351c591fe46742f68e91238947663c09128a3af214c48a51d59e063c5a8e9c1f11229474605a8f10a39f201c40883cca39b171c2e687f523973a5478b51c990f2171a8e3c51f20c147167858f16a38739ec83051c19cfa3a0483051bf920217f426f863aa37b23fc2c38489233946ee05480e2a373373478851b7843a24328dac5190a3e3c4a8d9c54723633d6c2448491217e23e28d7c1f30cf224028d6c91306e610528d5c78711c222ea8d4c90d05ce44748d3c2450492245a8d2ce1b1c4e04128d1ce171c4204128d0c4230891467e47c802d124a00ca8cec5e911fd466e47f85d30bdd3ece47d85651eab142487f8fa1898244a27a2c8fb0a12144c3a487551cfa3c4a7aec0f31e213c6e801863c9e9f445448a4f4b9e962a1a7abcf571eb33d647a78adb15cd3d2e7a58e631f5e2a227a5cf4b1e32279c78d8f5d1e9236c47a38f631cc629a278ccf191e8a3e7c4d489a71f4226e449389ba9e9f3d3c7aa8fb115322a5c7d98ab112a22aca8ccd1991206466c4828c1303de30428ccd199122a304c33b8c10a337304c8818c10a333304c8808c10a32f334c7948cd4a32b465447e8cfd05ea33ea8caccfd0f2e33ea8c9cd231e5e34928c8cd35229634ca8c7cd3b1e6634f28c5cd7b1afa462c8c6c8a11205462e6be90e11af5459e6b0916712260f7c6b151679ac220fc6b1515f9ad235ac8af90d9a1b224528afd15f22ce244a8c4c80d223d461e17982f51175461678a906506b60f3a8c1c8891d9e1afa8c0c4b71e2545fe8328fdea2fb16bc48c517b98921a5c625517998b6317435c86ad123145de2c285c6a2eb45d48b088fca2eb45d47879173117545860ec9160a2eb09cc3c9890ca2e7076c8b0517183b223f28b7c5851fe945b631d8900a187430c47f516b9e5a3c4a8b4ced11e25459e6b483e71ad545966c68d8ea2c70f9420d51619206176447f515f9ad23fdc6b5515d8f2622ea8adc913058a105a8acc50d11f5450e47d80a92285455e8948900a19f09dc867515594c613a4532515387a239041e65151817a0a628a7cb0d0b4e2c3a8a6c5a31231452e1b683711226203c4855149921a1b944cd86e2a28f0b941768f10a28b0b048a1c0592169450622b88f8a27f0afc489513d9e363d7289dc913058a106289cc8d7122944de15f8322a26b31243508c4aa267316c62e822f046a245a898c69511f144be1548324a25b0c9c19182b3222944ae05180bb222944a626f84e71e25449e46c8914a24b1b94486512391a6245287fc50b11f5440e88190fea243158c47e511f8b0e11bc2e3511d921a09844978264a237198c3348903223305fc4804fef871e3fbc2f45117817a029488ac2f905fa3c42889c63d1201438e87188faa22343f482190e3a1c6033c072510f88ea20342e34ff586d23fd4485510d92261d6c7fb888ca2171bec3f78836a213240432f863ca20f04c40958f14a1c7) (ReplayFast.packedGroup 6 0x31dc648534598ee32329a1cc4f18bd3cee6278c64a403480479d5227a44e3cea79bd2011e6d48c69138f36a4672eb49195075a0ea48c27a4cbad246148ee91d8b94a0f741ec5cd5191a3222d0a98ecb2916853efe5948b489f532c045894fbd96022c628b3d1671f793ed67da8fbca44b48947d49199a33248069009035a06a41d683a9073a0e641ee83d9083a10646468c89207a40e3efc8c7d167231d47be3fd91eea0471d6c81151679e96459a78ccf19263948f691e8f48a63748f498d4f4da47a3d329a0d23d2639489691e92249f5348f47d45199a47a4662900d23d240140d691e9034a0eb48f483a5073a47a41ca83dd23d20f5420e91e9082a32348f48c85207a47a481a7dfd23d1f7d463e91e918ea2cf48f48b3513da47a44f28fed23d23f93d2e91e8f4aa63f48f498f4fafa47a3eba99fc67b10994cf63d487a6a6771ea435453398f5214c299bc8310e1d4cd641886a6a66720c42f253319062125a997c86b10914cb610783fea6570c4c188532987520952993c3a902cd4c961d483a6a6470fe41fb5321914e21a27a8c42904113d367a68f50a63b3d34550531f9e9a4c7a7d7cfaf26394c6e7d7931aa27b44f454e51fda3fa2a727a4cf4915394c7e89e8aa2a63b47f4551531b9e922a8a7a5cf491e9536c66d88d88a3ff47fc6c353199b62361a7a0cd511e814c5e6a78f409f5735447d54f9f9a9e3eaa904d2091a8d3d1e7a38d46a41f483c7cf4fad9f5a3e7a98ad20f1a1d3d9664e8f649ec732747b1531399363d8a988cc7119094c3e6378c84a42f31c46434f359e6a3162911d22318b1487690e9216a4534874914507da0fa48a2986cba717794c2e5d28bbca6132e945df4dad96a636b2902cb551b5946565aa91949eaf3d5c59d4fbb9eae2ce27d8cfb11f753d467a89204a60f3ec4902513da27a2a0a7a4cf49150547f67a491fca60b362c6c74fa393723e8a8c6c9bb1f4547ee4dc91fa9f4f26ec8fd5193a3263512908d2111f4d3e7e9088d109f4b48446855197a32e34227d3d1971a193d267a48a689e9b3d247a6513d9e9244f28ffcd7923fd36c66bb91fea31735d48c54f419ab23d027d5cd571e813d0e6aa8f42a41334749044f479a364822907cccb241d3eb6664920e9ecb32c47b24f63995e3d927e9ccad1fa53f166558fd29fa332a47e85239994e3f427e7cca51f9d48de6518fcea44b48946304fa99f523142912cfa918993cd661c8f34a44730dc79a4f3f986a3cfa901cc331e7d3cf66188f3ca45730bc79e4f3b985a3cea79ccc2b1e7546668cc8f389e6f309c79c4fa99f523cda8cccfa91851485e6009216a4532ffc90b521997fa486290acbfb2431486e5fc921aa4272fdc90d522d97ea48b2917cbf324594806900922ea44f2fbc9174fa99f52489a900cfa917e148765ec921ca0fb2f5c90e521f97aa487a843cbd3243d48865e89220a10b2f3c9105233979a48ca91acbcb246540d681a9234a4632f1c91a4fa99f5248c281acbc91f533ea45d55075975e3ea67d48b92a0e73ea45cb4dad96da36b28cacb6f1b593f365b58fcca41b2da47e64fcb96ce3f2a905cb651f953f265b18fc89f8f2d847e4507ba0f63f1a91dcb5d1f8d3ea67d4923aa0f72d7c7d4cfa91681420e5a28fa99f522c9a8c8cb2b1f533ea45885207962a3ea67d48afe9f7f3ea45814fc395ca3f0a7e0cae31f81463e8c78fbe9f7b2b7c7df4fa99f523ef28c7cfa915c13eee5608fbaa40b2afc7dd4fb9957a3ee27dbcabb1f71459e8b38fb69f6b2adc7db4fa99f523ed28b3cab91f533ea454d4f4b9f522a7a7a6cf4d1e953ebe7d78f4a9f533ea454051fd950a3ea67d48a66a27b3ea45354f199e3244f291ed23d22793f566c98fd4a2bf36547ea4fa3934e3e8a8fdc9a91f453d067a091fa9e873d0c8af4f419e8247f27a1cf4322cd48269049204a327464c8c75209a412481a8c9d193232148269049082a327464c83d52099a4248228c9cd1f2325483e907920aa42348449065197a32e4652907d20f20e548469089074a32f465c81a520fa41e33ba908d21119d9465e8cb8ceaa41f483c8425211a422421a8cbd19720f9483e668920ea423333c9085197999a465a79bcc251e6d485e90b9200a4334864909521ba4364852916d22d245148be9179198a44f489c5f6922aa4632f149184dad9b5a480a7e6cfcd24453f2e7e592249f933f2491b4fc79f8e48e291dd23b16b63f127decadd1f793ed655a8fb49e933d247b14fa99f523eb27a4cf491e8d3ea67d48faa9e933d246d84fa99f5228847d389e51f493e8e7d18f9f13794386870918ca6070b0c980d1dd12154bfe15e890124ba0ac47888183080e432a97ecd911b263f52829d053122547be2ca91ee9fb73f6c47d525f88ea497a8a8cf2922a1479623a91e4a08b41144825033a0662412815cf2920553dbe3828f6ea5f73d8426b52f99ec2135297bcf5b09294bd620a8912a347468c47e51a5a34a23f2979c68b120942368468f869caf395c48a52f19e4a026a977cf2702294bb60e98902a5d7111448a52e98cba240a973c68912093c8679085f2a5cb17bc47f52e38bd623fa970c5ed11fd4b7e3468904a5bb1a1c4824f1f9e3e155a96dc65512054b6632b8902a5af105448952d591a22452969c54d11f94b4601988f8a59f00bc47c52cd8c6e2402965c8891225))) (q (q (ReplayFast.packedGroup 6 0x50361e783d106ae5032a4ec91507b64194a4e5453a8a6172aa4fc3dd083d52767ef840107a9526e48a83e5030245faa4ccfdf076a431aa4bd29f1cee4a82a4ac8fd0912133494f549386ba52461f090c6a91f21c496254839002520aa46cf9f2917352c8538d48a62b31b46408c971f8a3d8c663931526aa3d1c6298d171e723e949178cc5246a48e45d88c93173231f47e38c67168e317462d86b723f1475692b81eb23a952268a5880d23bd521e660827f197d52167039298a4b3242c1b49258a14f429c7b3542d85d250b2a37c79328de2432a41c85310722242a40cc5d12ca316aa3fcc490456312aa3ec96d065151ee8da92c0a8f33d2491853b591f6406c23793b5216951de5c792731721415e9a08a99152e148c82b54759532148454b53bfa45e2d1c9df9234a8e72c3ca118b0ca77f4efc5d8547187c63c42a37c26f28d93a5e6828d07061a0c2c78851d5a3aa3a5c8598f071e2d51b6a14878b064551ae53180d114c951a6349926aa0af29fc98d905714c5519e645896b1911415e53f88fb26364d045328a9720ae3d7aa15c90d091a50aaa32cc490d3e312aa31c69d255d51866458c89049e091c48b545f86be3c52a21c8fb00b2510aa2ed1231dfe40a2a2dc7f10ffa3c5aa2ccb0f1ee62c32a2bcc5d0462316aa2ad2691215514e4c485cc9f47318c63c4f5f89da3d7a9d5c3dd275547ee8fd84511f454cbe99786d2a8a3162c47f544f8d2249aaa26ce411cb63c52a25c399256551262e685c70ffa400aa22d44511f5511e2c288fea88b11bc80d890b28870b2485a544185ce0bdc788543f913a224c9e5543da4ae07cc9e951d59d2e4752a1dcd491f3d4f0e02b93c2a3d3406c02591e90b8d50e6645824d191150de92e92aca86b298c2768a64a86723f49eb90b8a863240492e90cb07e23c42a0fc121023a23e4244941f217150be32892e0a85b0b84788542b921a1be49ef54298f2e1e5447e82f11219509e42990daa84b4e6c7cf54239ee63ccc9c8542182420474a04919ca83f194497151ef9e5e47baa0ec69b24b5506e47d8059208e42d278ec27900aa3c72a0cc06b00e2245aa0bc897117d50567299286a8273d6c8ce5411a4ae22faa07c0d31e2150361c48f14a81723f47b080af253e502624488f8a80f409c9f48f16a80b1fd49655403a36a4b62a00d09305824fe496553ffa00e40a29fec27312194fee801885925894fe6406890aa35f46bc48a53f789de45ac78853e18b624f829fad00327814fce645824b19114fc615d93aaa7df1a7c92453ed9e164f529f5c4b9099e3c4a9f4c903236a4fa4789528d921a469c946896321bd4fa630092e8a7cf38448654fe791f64f042e488f920363f9a9f2cc6918fa32647e28cc7262a3d1c68b8fa5198a48e46498c951916322463c824b18c63c4462e823718b54f8e6828d0705f60bfc78853e18b563c5a8a2d14511f54f7e34a926aa7bb23ec1609142a51b24349468e4d0436469a9edcf1124ba060c86553d9912e22f29ebc7410e9a46d29eac18502fe4b6a9e9c18502fe41828d3c0cd018e469c92e53d19a9647c46a453cf91fa3c4c8da84b921d14f3692b88bca79724540f68902a79323ec956893325294f1e47d80cf055e4ab29e2c5230a363c4a9e1c043122d4f062e5897f0b914efe7e38b98a77b4b3474092c4a777312410f8c4aa773227445f53b7901a463a9dac0af11f145362cf914ca767167c2d190a4a6df4b2c782890b26de266c95b537584fe4dd29d8c90122523c4c2fe92c6a75f198c88d890303f63e0a9d6c5e10bbe3c5a9d5c21b25154ea647e8489274f12f494f53a59216122424888f9121a4e8e0278f70a743245488092eaa73f440448a51f9967e47e459e539d921609c4857539b9a963d9c6a453999a9642746a45397961e04cc58650078f36401a9cad2852727036c06b8f10a72340ec875538f922a3c541d290a79e4e429a9bec27b26f94d76972919b26b94e3648987f525963c1c2e5538b953203c454b538999161b34644538798ba08cc62d53859d823c4c73c8e7b2575392e8658e4b20bd42f685e890ca7073a4c74892c8a703240488390a8a6ff400c2e4537d84fe09cc9ba890ca6f744a442d916ca6db17049b68fe2a6f323fc2ec92e0a6ef3a442ec9370a6eb242c235869524914dce86892cb1076216c78953718fe61ffc78b5181898e46029b7c90b12261fcc965936d9e0a49ea9b5c6f312314d4e1ab83611e2941ee682935b1a0d41ce6a590a71a914c3608c92eea60f12342f4509fa13e23e277dd0d11df640c289ccf17215644e28c7c27b121544e64279138a13f11ac84f535b8f424d6a78cd2071e323edc7e08b05231e3ef45968fbf1f8e4c1c7e18b0716362ccc7ac8fbb16422cd49028b4f241a4c348398b4b24162e8c5cf907b17722ed45d89229243e48849199223242a484c917930f240648ac79c8c5718aa314c6358c6718c6320463e8c791ec6326464a9352a6d308a483353678652259c19353658446419a9b1d06312054d863f9935f90b24a929aec5d91e2d4d6e3ce8f129c07380c788535989ba3c4a9abcc8b0d9232229aacc6d18d24c4c6408c7d192e324c9a9cfc52472331c66293151f4a345c7a3513784f644da9a8c04f11f149be028926f11f14d3e1f591e6a69b44547ee8328a6970b2c3ae8912a69323ec23a90fea68f) (ReplayFast.packedGroup 6 0x4c4c64b8fc5198e324c91c8cc5241e323c91b8cc324224824ae9cd1920e2465aae8c91511f2570c8c68fa7222a006482c55cf87ba0ad4174822722a1573654c8a9728ea43c448155cb9e2a0d5c1f092a6a63f48bc9168beb1e9256bc98f55c985f247caae3cd152b8b464c6a655c391f2463400b8fa6ab83298c0628a64ab7f3f04a9d55bd876a4baaa48c357292156ee1b083db29c9386e70d8e172175539611494e4ab7351442c39067045223e2adbc36107b64a9aadac181122a0f94a4d8e1f20b156ce92493ef2b6308ac47c54fb86d253eaad7cb3f0bb62cf2ac7ccc7241e3e94ac75599ab323172ad6c46908ea496447c55ab91fa15949d455a988ea242c1b482bf29a1569e2608f12ab4b400ca8e554fab2a553c8219564ab473c1c7f155a1a90a42d2acfcea324f5567678385c8ab370c9422092aaab331adc62d55978e821d34789559392020e44ac9559585c20be4193554f9e22410c1748322a4a72434929954eab27419488381811f054eee9ea81a2a8f723f49f5947aa8ff51fc9dd88f8ab230294788558f9a2e3d1aac6c1d51205562e2b492aaab132c3c9f08b0ca3c701248f1558790b22242ac2d2c120c23d84aab558388620f7c45e4e75a52639d487f5581967e2cf4abfc5db02ba240aabec90310b621648da90272a193ec60bc8fb0a4a324540f89250aaf70d5cabcc3e9254d55de47d90ff131a4562abac1f111c22452ab9d0c52ad155c61b592d69f57345c7d58d15232555be6a9906f1f3d55b662e86b318b53a7e74f92d4a35b0afc8d651cb8b8e4b9440187f71e1e472aab5c8bb116e50fc42191d4aad305e42e3555189c25542ab3c2ab2acb0bf4192556388820f3aab0c91305560f8c863555faa224b82aaec183222a4162aadc5190a3e43e2aacd52707b222daaabd273034555560ef81d511fa3d4c48155538c8e4b82aa5c65f0cc6552aaa8c4eb22d64e4aaa7c2e1064d5536489880d0ebe4342aa5c915249a2402aa4c65f0cc624041f28914aa8f124447f5545871a0d841e65543879e0f341c69064aa834a7c73e90e8aa7f40b49504e499bba3922840d08111fa4fac9e78785253d49c61c79270aa7b012c92e80ec9f87452c20790d0a1c723ec02590e29b5b02bc0764f19912e40a29aac8eb215620e4a0b505785f20ca2a32d46520ad53f66a194fd26a94c56a7e8d4326294f96a7e8d4327c93ade75b94fd28ca350c78c5211a9fa4842912ceb728ca48928ccceb728ca466281aceb728ca40d2841d4651d6e420a903ceb728ca481a7ddcfbb1b5948167dd9204a32b3eec8ca523da8ca48f298dd465263544f6a32913ca3fb51948fe4f4ba8ca3d2a7d7d4651f5d3ef675b8fbca2cf51948b34f4d9e9a3f0a9a0d46526813eb6a7e8faca4033adca329200a41f53f490752099a8648227d4ceb71f513d1e6a18f46a327350c8c94fa5a9fa3e928cbd4fd232d4646a328eb7232141d675b946520e93cdea328eb71e6d54ee75b8b04aa733adc5834f599eb22c82a9bc0530b8d54d60238916a3ab46bc80191d5120154ce17a82f3116d39f673e95319db63c4aa97c3df1fee21c489d552d85964c02a95d27302fe446c48088532a5344a48b65527907e0f7c48955258b2e049447c5523a2022454334866312023ff44815521a23e23e28efc36923bd547e0d792aca003400448054af92161a54a57551da03601242e4551b8cee198c955551991fa46d496955178df61bfc1e6551582f2544e1398fb0a17f42fc485890d10124adc93d822b219e3932a88c5d70ba224629f7c90b08de4fba724ce5b1c91543e266858d0c25542e47d84bd2a15543648192d9132a4b6aa85c46925255426a1588f8aa0f1a64957550599161b2c644536586c64d92a81c69724915406348925aa9ff48dc7e79345a8ce4d127d8c36b07993d4e3c08f57913e22ea939c18b24e6240a7ddcf591f762c947ab8b0d12aa2c3a7a6d4651e9a2acc5588f531f61519e64f9467194153f6673930319d13d667ac8eb795f6514457e546593c65194485847b13c151964f1946511f601744f0546593c611dc4f04f57963e3d5a7d8d3411f613a4e74992daa7774eeca32890aa80f501c4814ebb9d763adc8a054fb8592431aa7cc4690b0e171aa7bc2bd07ba4932a7ac2c5298540de07985271e223cac81b54f388de4502a78c851259553be4b492a6a9b7060ca6d54ed80b20b0407654eb94c64e4c53254e99892089462554e7844653960939066a9c7396478a54dfa006537aa68c90b08ee11a49ce821d11f14f062e585c92782514447c807329a1538631994dfa8463e0aa6ec0d501b23c42a6dc0c3219553660ad8902a9af197c34754d5a16a4a547068dcf1e2145fe8bf8914a63f4c7491d54d188ea242c23494d09f5f3ebc731931ea9a7372c86554d191f202dca67c47708d2533647c94cb843a4a02a64cf730b954a6e94d8e792281531e13782f10645531623a890aa9870bc491f54c186d209ec1e654bf86d2242a89cd139122952f654c8527152d52ee8138e85a5b23a149644e879d063a1c83054b99206409c96454b7a12642d2a5ad0db133a40c2a59ce471f0546be88091aea963400c2fd92c4a95f11bc92454ad843e242aa55c11b295306040d154a79226529642c92caa94723fc97292e10b163d6c94054a1891216448ce541fa83e23f2a2fc36728bd)) (q (ReplayFast.packedGroup 6 0x561e2c1859526e2561c78b4ed991fa23bc76c88bf2c3f0764481864725c93b6676c910f122a23f441f883d03b2240caff9617121a587c6e24ed991fa3b640ec89029db323bc0ca8ed9107222fc32392e49db3197c4808183221e2454880875f11fa23bc76c890d2c2e3facb12913706d60f9420f82b52bba44541938fd9274209fc1d690e120ce22fc34b887b08ea49227f5c915230e0bb4a99914721c247341f88fd8ac4b1d7c477935d233a4b943f98647259622ec78286d90dba4ac413d912c9db3443c48a875f11fa23bc1788ed92c3e58947f59617298609cc827912d225644546ff930726ba4a043f99621a4de4dbab0fc8fd05e20be48274feba21e37166e28feaa2bf45c4a6385630ada23bc796915f221e587cb108dd11fd723f448682f1122a530c139904f1ef23faaafcd5f9251e39344818dff0cbe3c446e98dcb21953fae47e912b121a09cc178910111de22fc7f58ed9107e20e4afc928f12064d7432f8f311202588c7268dff1e2247346e98dcb023e045c82f9065027a05041eb562387120e348fa8f15030257fab10c8fd113e07644814ed99eb64672b0fc8ef2aaa3e328afc56311fa457c47781df1f19457e477915f107a587c76c88b6ac3f20f447788bea2bf158c8af88fd2c3e0764481561f91de227c45f515f8cfe308479688ef22be45c48b28915298e15b42b188fd0aba15ac6c1883f1072587c4818be90cbe227c33089011ba22434b1081832c4a35c498c8901113e374448696231a262f0c44f8dd1121a51fca3b8ba915b63d34a9c8f59272e2c6c59b95af169e4654985907d2446060447e82f1194241c43af8ab3101a11d42c388f927ce251c0398c7316ae4a3c906852b17422a649ea8bb92682175c81390871f6e22ec8bc8f31242a3f0476b930f240654ec645931318ae2c5c6358b3319022d2c64b920b1f8a2e745da9085242648ac62a8c6718fa324c91c92cb1e0a521c85f8389071a3c52b12cfdd2985588e0c188fd05e23cb43af9189101a23e49e0894700e64a3c29593d5204e09cc78383231fba4b2ab10c8fd28a257fab0fc56303b223f2a92d0030b91521eab79487198a563a6e8c77d1175544e1c49512a2e3158c8b851c39cee470aa98cf0124f55176a2e9029204e2144a98517191de4d8c47e54c78ac6531c48a88fd11de4d8a7aec0ef1eb9531e485856d298e0aa42b188fd11de58248b88dd105e254cc8a3890d107e20f4b0dc0a32c2e584c48081df208937462b1856d298e242c159960911fa23bc6e8961b1eb64674a9291cd26cd586e2b1856d298e242cb0491712c363742b0ed02725b24ba444e85fb1e2d586e41c82b312ce23f4477961b26ba3cc41b7912d064e028c8e681df251e06448fa9617208a3e346e58391121a548c1c4905f027a0f5ab0dc2b311fa23bca9291cd26cd37462b1856d298e1d9448582bf2c1245c447788bf1df64344400889d1e2e409c6e88f5b25c137464b388fd225a028c9ae95250b0637426e2c64725c9580e7ad928ea2eb3f4cac78cc52c2b48e47e89467191d45c68b88902ac130afc3b288ef2c1222fc77d90d1100258548b88902ac2b22748138fe325c9582615482bf0eca23f4477883f107620e441e9609120658541789187228e24348ba85872c0623e28bac8ef2c1d580e44f8f251e26028c44e81291fc6215cb015615ac12240c41c883b11fa23bcb0a8967057e1d94896917511f23c9447e960f025215fc6e88f5b00e64b8448685d9204e582c7ff8f1310ae4b2a6e8d28f1ba2371411c8f86ac1f4e349ae5175a9f2161c3fa935cac2b44ac9b3560983b223f2b02c1d911f9531e485856d0ac623f447794c7121a5814b049527107620e441e827b064a0c8c17c82fd2256461c1768f112c2a45d4b0181d91205580e477960b113a580c0c181a2ac07240432f9602a39b0be417e8f11225620f4a93961303b2240448181df208945d62b6856311fa23bca2892e52c2e51448ba91cd0a06583c81381d91205583eb0b94510fea4e34b07836920062404b0cc3e5083d585e08e8121260e23e2b0ac56d0ac623f413d832305da0c9417c82fd1e2223bc8c3960910765842b09c1830345584679288ef03be07647c689032c1622743238f1325ca215c7f1560f9d2a23e42cb93069d2b047409485caa2eb3c3c8ba918706453a3e7478e9525c9583613d8324ac171df47ab560991fa23bca99827b0645581e4a7928eac0b24542b188fd11de4d8ab01d0032c0344a496655ff928e068aa63c90b0ada158ca6388fcabfb0bfc17d935b2bf73c947885531a5b23a14a9855f983b223f2964c903112e4b22afbc4f922d94d8e0ef81d926c54f9e47c811d00e6013c10e80b72501384e70993e6abeb158c25e9292a7474e8c485552d922654b496b55f391fa158c9d455f1913a075448155ef92260b1496b501f921a1a5480f5571aae2244aaf6c27b05820c8aa7dd4fb1225477e48982c923bd57ae9628ed3258d57a63c588baa27324544729138abcf23ec92e904725313f867f0875b11f557964719416abc73d6c039919d0b2a23e2705d2d71c164a9aaf0c4752397472ca2955df9fee06cc96151a9819a033c06180c7121a51048d480732182497270fd0591c3e45faaeec91507ca060c0c095b51e22382482c55db901a431aaecd4df0b91575e3c588fcabab09c41b483d4a41f) (q (ReplayFast.packedGroup 6 0xda42e388fb12160b149da4ed7ac3e3e32884c913254e3fdc1f29109200624028cac8970cc64182a3bc91305564d3a6e8c2c511f55116a2285c6ab2302f4ac8562587c6479a71fce3f12014a6647d8feb016a028492e904325313fae47d90b5252a030c8214e3f89de45b26e2c049226344c48f654d39206409c8da92e9132e4b6a7f6d02725c5533ea67890aa08f012c9fc90eea1fb43f482350ef8092406c2e3509b91fa1e5ca8c4f4191f61d242739284a1271d7c8498fe8a62b45ec98a545da8ba240a8c9d1931e813d667ac8b36aa733d6459a4f4d9e9a54e27afca6314ca51ac7af89009b5f165c09488f8a9c33fdca70536d8b864db2a06d545281940de0779036a75f19a49d7535da6ba23faadbd5b7122546060ea8904aaab0784aaa55f5abea23eaa68c47529a13c760bd8f1ca76b11d49da540b8152502a9d5c2b9275547a602c91e8a88b11a4a2254a1a94223faa49d49312254c1e98388fea01702d480555bb871a56ea7e1c83f1f8547ee8fd88f8a5f3225c830559d98f231ecace8c74a6430c6c9594f918cc639fa925c913058a492a734c3e52a754ca66458c8918ba316c36486b31e254bde46f88baaa7720f4a9391e69f834ad44ae92b29f773eec9858f4d2a723d6459a8b4f241a2e845dc922924464d047db8fc12a762c745988b4b24162e745da921f242a480c62b9311227a3ed47de8b2d168e3f1c5cc8bb12442484c9158c5529fa314c79c922f246a48cc5e18bc12476453ca359190a6630dcc15f92d69f37319c6318c7d18f23264a43518389164a7a8bdd47f22f62432845c8ef21153afe0ec88fca66b549c21590e1117d443647e8565253d45a6981831d064245a447088ed11e2267c3df88f50f76244c15f82c5081a100c1ef910d266a0f6445c53359202241448a90e125663f64a1f81ed1206227c99a83cd1c72419479388fb121611d49a49261252644a475f9248a66b23ec485817911fe11d49a492932252578475f90d59fc61fdc924510d87be241485d843121c222e28b4d30322d2244c41f910d11f60b0448591cd922620348684db39fee36ca886d169122620fc88687b5086222da886d169221a244c21890f7248e23f2886c31d22d2244c41f910d0d1e4f04a9181d5239936ce87088cb1cfd4736489883f1206198c7ec842b21c222fa9e0c9050ada3f5a8b4c2c511f645a4482856d1fad45a68b483d907be3daa8b4c1df11f939fe48a91011fb150ae4868787285549f615f890aac2340bc486518791f611d49495609971e49cc5c8545183b223f2b02d0b51c1a4a52805c2bd07ba4a2aaf5d5eb20164b1a895c77d116d581eb0388fca2bf158c8af912aa12f123434a92e3212e409c2e9937110ae1abc9659137256d4a6e34a929aa6eb20fc41e95fe9db3240c86892cb10b6216441d8839204e3c5c76c8f129c5b38b41b29542a0a30e441c49050a25723f447781df1f19567663994812685521e64a8fd32c2a521a76cc89d1d09531e88a8fd8a2e30c0448b515fa2be45c448a94c70ada158c47e8ed92b3a20fc41d883d225621ec9ba8ff92c0a240c32f890103065144aff4ff9aace451c191832705f23f729bac91522021d7c2b188fd11de09fc139827b121a4dd47fc88f9025258248c383e51202197cb028902ac1315b42b188fd2c12240432f81d912055826139890d0ebe09ec13f891511fa57fc0c1847524921a5cb04841320ae4a2c9a65609922a0f94880841f06360ad4aee93a1075a419a895c56d22e2158c2b594c722be3b64ace883911de23f4895827304f624340ec89030ebe2034b045187a30e0c5cb084ff99ec202a405b88f908d6261434a91591ff249f473f9168ac37240489492c2ac2343847ec512b91de2454880875f11fa20349658ff722560c9c7ec90e1230d44ae40688fd22560764481512b922a3b64ace883f107620e441e912b121a23bc3af92cb2c220c54b0d912d2c1311d42bf936f1e2e22749bc88bb0db21b74924561b8ebe23f44778f252c363c4cb048ecf08ea437695b899b24f5584647e88ef064a0c8c17e91872c22451a895c91510721d7c47e88ef05e2413ca6195952256437447c812900e6076494789030cbe24049e0902725c2473440692caa39b23f448a8901278223e4039912b06020c0c41e883910761d7c43791cd1bfe36cc23c92809b67240c47e88f900e60bc46fa8dff056e0acc9678db32c4243549438389266a3dd48c18f131f36149c43680f9266203ec97b93291cd23e4299ac6a5266a4c8426c8f9b1d5e3b4c97c9158ac431b7c36d9248a78323e4039912b05e220f441f875f1e621fcc9658f0727824f9c8e68dff2c464a04b108e4ca1bb0c0418182f1107a20e441d883f0ebe11ac2c18597130a46248e68dff056e0acc97090dd1e621fcc9b792cb1fee216442b890123023c4cb11915909c239346d7909b00e243ba86ed1611e2d567647e88ef117e54cc87081d9128e240c32f889d0c8e4b847ad8985251e23bcace891522021d7c86e559d8ebe203423a8fe32b3a224286ec8f90252240448a90dd22961fcc9b88fed1e4e534c8188ff71fbe3f648bf839b07320c0c6e28e3f045a584c88a4dc591f23e3c94092cf008e36cc48b54d3922a0f947ec917f05f20f6c20f96131fb94376480891521a243741b58fdf1fb2564c17c83db083e3f746e9cdd329a5) (ReplayFast.packedGroup 6 0xafc4858ed71dc21e343c9877d232a22fc3089633230d465647d82bf12163fdc471891507ca240489491950cfa3afc83b519591f644a423a90fe9dc323ec48982bf121622e4308963308ea4a4a76bc91325ae243415f890b2bde23ec7fb8ed711fa45743c984912c62238c45c9149253e4a8448a8ee11ec23b041f281a3120225649399129120655248b64ed792262434a9492d7056a3fdc70595ff24e63b5c1f2817f030624544818f1111c6446c8ca92c92bca42c479680f322ba22ec8148e6d1d723a9474595fd1f32212c99c933d0a5e3abc3d2552991ea1e1c45d4ed7920257fc9398ff712b2240caa491130b4a52e2845d0dd121538eeac383651c7256dca96838d121a23fc71d811f211657bc76b88f9091a23ec3c988fd0efa1e347fb8913218654a4aff4ed791f61e4c47e877d0f1a244c47f80b71dae425c8618f5b091a4a0276bcff72bfe54a64ac92731206225caa4891507ca54a448050978f261df43c68913212e18343c988fd115e077c76b509791f6425c8ac91291d7e240448183e524a9422eac383651c72244cadb952d11fe0e344868e3b0716047c8458f5b091a124447c88fd016e4a04024804f11f6242c84b955327ba3f6c45b53dd91f63fdc47188ad122a0f9448093dd2be244a487f91590cfa18248b655f1913e076448153dd89965402aa9c38d121a23fc08f849111fa561c48995b71fee38e479795ff12b249cc4818897113a552448a83e51202400c889508b9fee244c96b952d121a422c47188ad122a57bc15f83e511f6242c8a48edf25c24674aa993dd1ec2068c4ac927312065524328916d09e24a840ef92dea7bb23ec4809501275e44a433e963122da23f493995feaaa723ec48086070c1a54049d791290cfa45b27edc6112c663f6a845c8b725c24674307908b11fa58c4b22508ba1160764481508b8c8e077c7c65645a53e4a847b086510346256448156318ac658c2ac3c8ef2b0e23f4b22908b20aa23ea845c38b071a2434ac388fd2116591471c811f2aa6240c4ac81a3015e4c1c47c555391fe23bc47e84912aa64572b0cc2c52c31561eb2288ef11fe0e2cac3915f1fad54ae0c19114a12f11b423c88f9009e242aac3c11f1c720e2c47f964511f602a44779587116e076441e838d1206425c45d90e12a56245471d93dd121657c4ab2950928564a047ad9553aaa63e32ab2d641228e0ab4ab255f1ac8a54ac48a8e3b1c720eb4af8831b222a0c5c94555f1922a23bc95a91011f19592615b928aab0f23ec05496452a5624541c6890d1c7638e408f94290f0e561c41e937503b2425cb2489012c820eb4af8831b21274a2c88a5641864e0c8c15b9114ac9323bcb2455f191f623bcaf881af252a012498388f8abe34e847c656499206197c7c65097920623bcb0989010cbe3e32ac3d429071a24343c388fb2bda242c3be878d015254ac48a88ef1c760e2c71c8f2f117e0764481889d2b0e4c0c16291ccab0f23ecaf6890b11fe3fa41949057255a4a2c85a88f924ba445480d89011e4a3c4c80e9587212d59161c6890d07163cbcb2281df11f623bc47f88fd22ba1e4c24888b72c92156caf892e1233a3a4478b96411d2220ec47e84910f2623ec8a281d52aaa242c48193710ba2175c73988f921263fa42e082c526dd39ce485947b0d5e1d14739564991fe23f4248879325420754481865125c1591e32892e0ac8b59140ea8902ac8b23fc1c5915f11de0e34486868f11fe457c47781df11fa45743c9849126d71924950552b871a24341c5952b03be23bc47e915d112e0754481552b91de54ac88d8f8c9ce7242c34a92b7256239cc232936aaa570e34486838b1c72047ca95879311fa4dd4af281d9120554ae47788ff116e22ec7b4883d112a240ca9588fb2c82590e4ac81a2ac8302bc05488f9237a23f2b1fc6af256d54ae41e883b22be54ac9ba963ea60f23fc2c39306aa13012402c9508ac7f068c47e8f612c7b124494f5509aa12242ab1dc5630d1d58e6832917f1c224ad2991c2bf058a242c23a88fa9bb310ec6ec8f9304064c8c1055637aa8641944b783d2a2af23ecabb91290982496aadac011122d4ebe47d9129250943667ad90d8a13323fc2489098a5ff23d47eb50d98f2e040c94f54518f2e3fc4179929eaa4731d4a408c72a32b46544815109a722417ab14d011204d589e4818eeb113a52e2b19d63311fa210c0ef890503b2589c486883d1226183c30595272c524b9448a9161221223eca7a89931f1a548ca2851099086241448189131fea4422a28c8fd122651448a5836b06c20da42e585c721b2242c7b991e51202101c97f94df275e56d2a28c913254e5524a288902ac6720f4b19860f2a4e07544828563122623ec98995eeac6b492c48a5633ac66183c4818843107a244ca93914b25ae0afc48587f726b958ce41e89132a4e183c98992d7057e242c98196332c6a23ec7f981790c1e58cc8ce853311f6158c422860b255646bc83091c708ea495c8ab9576ac6b244c98995eeac6720f4489860f2a4e24142b188fb262657bab18d5ef11f558be48a885f0f3e20ac96a51c79206227c8e356278c1e589c48281df214223f2b16c82b2a2158aeb0f88baac4f20f4307860b2a4e589caf788fb0ac6210c47e81d912064d74775962922122452b14c8e326c5589e41e860f12264c4e8a5836b1fea))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c95d50cfa19e075448150cf91fe1ecc3de87bb0f6e593cb29940d219e09fc7d8938524c607b49c291af280e08448d78913079a0f3c71e844120ca0cb47938433117650fc44f8fff1db1501e489914b21a24b2ca5388391076216ca0352638f661ef43dd964f281a3ec448994d721ee078493188fca70b077c47e81e11226535c9558179116e498c41c8daf2c1d498e9319247034539a673481d503be240c9c290b511fa23fc489936511f21224a4a908110b640c4a9381a31b5e41729c2c8ff275223e49b2890311fa23fc48993852296200440687f51ee2409c486849125c14e1648188fd1226434484a92cb294e549c41c883b0346216c31686210c66409c6d79519238e4e1476c53659226406c024804b121620342e48633259539a647f81f102fe06c495680ed120658e4734817900924aac47c81df2be558e6481889d03c222ea734d01b122639a486885c91072400a734c8010fea39a27d8d40d2ca6593c48081f11f62460487d8f7b120605e40f088fd11fe240448987b70f761ecc45d9263116e3da48de924721c2227441c88f9295658e4485804b01da583c6d781a3035e3f7c8bf83af26c958e6480827f0df22034486949b2c72030c0c180ed2ac63dcca8e5639ac720e3411494e5076a4ad418c9092ac734194b1c92b51e220c64945c22725153ec6b279653219e50343db87bb0f7a1ecc7d8890b03aa07840ef8903117623f447f868f237a191c47c92e525c2012c6d78f5b236d3ec6489827f0df24ed4406890d2596085c7fb890103e207540f08903117623fc7b490e1113a3f7cad18e2d2b25568e2e395a30b91433ea0689130f661ef43dd87b72c9e594c38290cf0e0224347d888071ede529c86892cb1076216c9f8918127b620ec41c9407920607840ef9555117623f447f889d280d4f6e8c089030c4a3decaaa88fd2a323c4c25a8fe6a7e31eec3de868f0cbe07544814f6faca624040f8940d12261ecc3de87bb0f6e593c38290cf0e022434403949b12164b2c8688ff72a4e3dbc34793f1065a36cc17788baa7e3240418c82fd27e24f6a7b7d40d12261edc3d987bb2ca61c1440392cb1fee07c448591811ef6240c0f088fd1ed222ec8de90e111f23f7c02583b71edd3ec6a4d890b12260164a768fb112024974174821b27e23f0c8574fb183c223fc45b81df1226242c8a288fd275223e49d1811d2aaa452c9a892cb10b641aaa06d40d0f66594c8c08903058a3ec4380890d0f76593c382890b2982078445b952f03be23f445d8e4d249a24048de88f91d16087402580ed294613a4326864722d939363d987bb29820b1447f88b7212222ec44e88fd0e0a242c3de9263107239341f28409120255aca1093a52c8a4b82ab5d3f5200623e4a8e8f6e9c9b0da420f4e699fc64d72a06d40d1cd246f447c540d83be23f2734c7bb1f62594c16290cf0e022434a4d87051216593c3de95cf2a7a39a4480549b85c20be41964e69a9ae07544814fb19f6223faa60d52707b222da7d8c2c52ca6593c3dd87b303c2077c0ea88bb116e23f448190e1113a549c7b48fb1042246f447c94c112020f9473494ab083e595e1b0917ea98305e4a9382c521221ef4a60890b24b2477c745890d1072533480184ff0b9153060bc952721224ed42e38ef9200617227d8c7bb03c21ecc0ea89031ed222dca9382c5212222ec870827f2ca6593c3de8fb129822404b2b92ab235e07d4a4d9005079e242c1ab836b0df21c1c37a890d276a503472691e707c6376419682e905c23c440c685c903c222dca9381d51206077c47e93b32ad642e40d1811b11f1526e1d58439083d595eb2982c503c21eec3d988bb21c222dca9381d512063da47d894c112021ef432f868ea98307c41f2841f07563f7a7d8c7bb03c21ecc0ea89031ed222dca9382c5212222ec44e90e104fe594c7d894c1079a0f444858361276a595c480924b03e20f94a4d88392bb1595e0ea89030f761ef4b2b92ab0cbe1a3ab2bc7b30f76078445b9527058a4244b2984392276393672685c89f6309fc7d8565582363c52b29c9150f761ecc0f081d51ed2240a951c4890b0e4a8ab28c04b01d93c6648a86711e31593e3de87b3281623fab00c90110b63ab475396009c9b075448181e1116e20e445d889d23a95056a0a8e4cac9b42b44c2935ca15b4b848ce8ef9204d36be6d788fe9d4b23f494f8ea521593ae694f8eb92a81592e80d847911f550ae631923918fe324a848d14b10f64b5a8eed1dd212157c647a88b69fb750a42a2928ea77f240c5f495af277d533647e87892c7938ee71d88faa30f240c8139187297142f613890bca6a33d6c24493512999475e0f581ed23ae24029eec75b21a152de28188fb203652daafbc8752bed554e8169500aac7240482f895d21514d869b08912a73f4e7cab1525583e24b7a84bc9151c6210848bf4e8b9d1623ea99ecf0f25d13a2e16092689d4b1e3c8da50b192023e0c88393910b9541deaa3890c9f0f3e1c49592cea36f124447c91b725013afe21b83d4a96b52d448951879dc64ba28cad02711fd3b861378322a72b2404865925d27293b5e2c29046a3c723ec16291e29c77012485a54b3a8520bcc45b55e39eb6578c81392e0a73f08547eb92df13324e7a724ce492965561e797811f06ca38e41c5838d11fe2434ac389132a5a56dc96b8e3b2bde) (ReplayFast.packedGroup 6 0x391c6ec509791f601040669294a7ef298c53294352b824fdab6fcfb52dbd38ae7159096aac7060cab156e385ca415aae2d2612b895b6eb6d9230adc348ec7a456dfa4625b767d496dbacee3d22b6cd5bf1f6e3ee45599475247944c647d8e3b226242d291cd2392cc95b5e1b59688adab3ed47d456d392260dacaf756d1a86e23eab67d23122f55b365e186311781374e1c483d49c4338846e98f109c034a9c70090c6ad7332844868e3128724f44b5c56cba4365a6ab64ca632aa2299297fd2ff12095b1e48288e320c55b1699194d0ad8708a49404fc7a40a4d047db95bf1e9a2cc4b37920d2cd62ee4914922318da485c91e8fb51f7a2cb47d48fbf1f8e59d45d89235245e3ce4b398c692b1e320c6458c892d5e091c91896b11e92420c91d52fd9b0a4bf2b60cc95191e48e491b96652d7f59c47d5cfa5232e3eaab5ecf392d7759cc63496aead73563c7cf56b79da63c4ab5acf11222a0aa419556b3829604648c256b191f23e9c8c6800d0026245ab57cf3b18fe5674b56cc992d595256a4a88f8a6f724049bd8f12ad4b242ca408d5320de3e7c634958f290e5a92b56cf6522e95aae4cc92dead5341cc7cf56a78d261bcc9245365a6ca3c4a9dfd3bf12015a969ab8f12ad470da4489569583c65a52b50d2372ce15a563089694a36f46dc8b25681ad02245ab4fd2132d364c52746c9050aba4b7c74690fead3b484cb4dd22b2cd14eb659f93ad16795a5e4858c7322f25a5a97fc56d25fd521e4858c732ada521ab4ad69503be244cb3e88feacff0124b3f569583be5a52b4cca991eba2a5ab4bcc7d2ad545c61819170acfb2414477915f1fad50ae9158f392cd259cca15567b9e7259eab4ac90511fe45bcb4a95e5122a18240d0967d254e457c4778fd6ad2b0764481554584e65512b49cfc72ce95a46909922f24563ce4b34967aad1f48f47da568d91c6225c45f567d920a3fdc1f295492cfa43da954c3e125515a2e53184eb14c9389e7108e271cfd5a261f290c6ad0f45fc1f08f14ad0b3ce4b39527f88e649fab41c96125653b7e3be88b91dbe4522b40c39904da0f3ab3fc04f24de242c87c90feacfb13c48b6567bace6563ab3cd365152d59de98e923aabd7400caf54f879f0e23e28d6d1ad12254c2e44f877d11713eee480912910ca45b286ec6af21b945ee79d8c7f2b3a324cb0a8c8f2cca48dc7d296711a2e465c68a9192ab8b400c2e75193a32641bcae253bf9e2644a4430916cac1358249df4e039c0645ec56d96091f7556768bd959cab7f2b6cadf520f9c06483a98fd609263d4c56b048e0326294f9670193e49d6f2b6c8bd8e031d6d4896b048adb22f648928ccd60915b6466281ad60915b640d2841cadb2105481e56d9206a2cf2b6c8b34fb595b63ed279ad17b1e694d0e8bd93429f5b380c7d65201ac122b6c9004f3ba2f63cea8c8cadb232141d656d960920e93cdeb048adb1e6d488e8bd9222a477582491d5205a40a58249855309ac1248149845675ac122e62b39d17b18a559c67018cc29eb33d645a74f4d9e9a2c72b37cf5916a159b6b048b9cacd758245d05669a2f63152b33d17b18ad59967018cc4acc7380c66356619e9a2c6a726cc7d18c63264726565faa224b927d1d56d1f4553bea7791e6a6cb2a649c59364acbb00547c3542b98da485cac751d181424742a7ec5950b063c5aac7ce0318da31a46418c971f8a3d94ac794fd198a548ca15565b84e6414286fc3e51f054a2694490df04d65062b2cd1cd0eae244aaecd46b11f55916531894d14c955ae6318e4d98f245d67019174aa5f0afc981927aa9ff4d1ca7f5175992a45d27e1c8ff26ba22747f153db91fa124496053f1a25e451c896512f85fa44ba7b7d15529d62402a9cc8f12bd13c6e78d8900a8ff409c35a9510a81b1a04a0652059eb22d5c9024f599e9a3d6458d947f120254e489ad397164951fe7a68f59229e2c6a8bdd17b121651fc89a890ca28323e4235869d2281423eaa8908ea9d309a413a89169e9b2b6c7a65135a26a53a447c548798fa318c64c8c791eca521a8dbd56f2631424e3c993fd28d94be6481867125f14ad644e88baa24b09fc139890d09224492840c9030bea46d48305407a80e4bf2a4ad18d00323e9a9b2c52b120536ee0b18dbb02bd52066368c81190631cca408c669c7b43e4aa98f12ab8f3e948cb8d172b8d501e8c58d84a573208c35592b8a4c7207495e53cb913e22549e54ff3901216147f9538589be43e295dd419251d56c634f95b09d0744549594ed9abfa0c9a8c3c69d11f1433e2448595233958f647e87932c7939a67188e2b260a4c649cd8f9eac73467474892e09c07330413f8cbe9b87370c70150f7920a552496f53e99b9a40627d8d1af24ae40a2a06d1af2555594e3db87bb0f7a1eccb29940d1f620c74160890b03c222ec47f88b7122620ec41c880d27d24b2c8c090f7119a5554b1c88fca7d3244c40692cb1b661a3ab1cc903113a438448996391202529c96590271e2e216c6d993e8ac7307c47ec964f9fee4b2a7d8c8ff0f661eec3db940d1f62244c0ea89032c9e58e40f088bb0c8e4b942bf8fe31ffe529ab27c7b30f7a1eecb279653281a244c7d887b71cd2433c0ea9273230e2004b139003258a21bc0f088b6a30f240c48990d12596529c41c883b10b6461cb1390271e263b648018fe325d2)) (q (ReplayFast.packedGroup 6 0x46dc48a53e598da31a46418c7d19324e6c7b18ddb1f3e4f947928fa29bb74e6c78a95c71f3d577615f836925ad4396930890aa88b07644814f77991609446444f5d8ad24b729bfd14b100e4b5aa2dd45b26fd4c066d79374a7bb4f744895683922a4194b4190589f9f18bc2e454a792261fd4a534f479fa23d1c68b9211268b5a849a28fcea6974d2c98052ffa56a3c5ab38d6530f8157264a381df2b92440c7c6520d9e223a5cb7955c9ab92077c906967125fe198c7c655e398ba316cacc86ad0d72578ca88928f1eba4b6297fc90125fe3ddc47d88ff122a0f94a6d8e09209a3e34a22890d2a524c1c870864711f23f7c97094ab07223d6c9a996fd21ca107a704c901122a0f94a6d91e72b6e3824aee8f1103463e0c6ed8e1ea88b510482694452dfa3c449d5900b1216089c8c488f8a88b01ccaf188f90fea161ca2255c983be549cae4910325ba1ed445b55c9a41a59c497f9527205e24340ca9417120223ec7bb83dd122a0f94a6d9431288245a4ae452ff83be4bfa704c2bd07ba479aa5bc8ff205e22fc48690e10c8e45fc9728361071a0f6cadc520d83b2240ab38c901122659c4906883903be52dc47c91dd1c1236bcb074e09922648340ef9033296e3e34881904d26c620e4a93937503063824b31890ca96f244c7eb883911fe161ca5b566391f6244c47c807323ba532c485880d25963fdc17896fd2e56089cb2454cba99623e2a5bc913296e583a704d10311f6244ca9493070c8e3f0c47c92e10fea47747ad92cb1fee3c1c6d996fd1fce54747048f111bfe4a02906c8ff1f9b077c7c68fd7116e22fc3d7961f113a3bec7f1567183b2240a904d527229621ec95356e79226201cb734fad9f5a48227a3cfad1e8d3f3e7e79670acdf59bc7e64f599eb24832b39d66f24193d367a68b32acc359845994fa99e9a2cc27ded66116613ed67da8fbca2cf459c7d45201a40259ca913d2272ce53f4e7e996629fa33f44b324f3f9e7e599a79ecf3d2cd13f367e6966aa41b4834b354fcb9f9659b2905d20b2cd93ee67dc95beabf3440cafc545da8ba2452b07d60f11fd4a26944890cad67048cb59564dac9a23faa51d70d29453a3674688fa9dbf3b7c4864fbb9d5a3eeaaa9cea72aa542b685688fe9bb338446ec5727ae4e2412973d2e7120947763ad91dcadcb3844b725689ad12244a7d8c1f11f6138a67148e48ac4f3b9cb1354f7a9ee244aa9bc04f2a6d520e46e9482ae5f09fc38654ffa9fe23eaa77d4ef12253f067e08914a123549c848572d83c22412a48d49112253e66a938f98ae5723ec8219436ae531e4c45b57278cbe3e32a2bc90b18ea515c72657258cbe3e32b91cbb1165a5c3a83ac6631f195c066368c8118d231f464c97012cc641d2b90cd052bfa341a973c56325cd5c7e47d94ff25261d3c8945717ae2e3dbab3acc81290231d27e4cfc92ce95c762b48fd6a00317f4800571ba46e3d0c8c55719a4e606a478d556b909e50129d8d60127613f167e29662a407480cb33538798d2318c6358c8318fa5ab663c96acab8f50e4ac754ffa2b2263c86b517d961e2c342d6917cac2b5854a7f95c6ad7313ac789538b96ae23fcb04931f27165a3a9e8cc6d19023d8c9e88f9f18d25ae463e8f1519324e1cab557179e5247f65318a652d1613847894e999d32586a9b2c6690d1d52f654b94bd26c9398eb6a931ca27b44f473191fcabcf149c9ea56c1ad82599a99dd33b10955baea0d88fb00b25bac04e95e6a8cf11ac28a57098e965c227b2d41712053d8e7b18f6528ce325ab79c90d19425bca7d1d07b1f455c56b4b8f9ead7f585491296bea83723ec6f98df50156506ab89cf0f1e2d50d6a1a8f1314c613bc5325711ab1e3874644503fa07e2412b87cb472d2548de79d959d18fe32546479615246e571eb3296712b8d3c760388f1cae1b23fc970898525c94d662729358ae170afc93457098f065072b83c8ff0fda1fe4b82d4fd26b9515647f858323355bd6b7a890aa3bb23ec8ee875728a9423e894908ea9e3244c3a494f0ad8348549014f39912622eab6fd23d2dbd5be647d8df12df13f6e7ad8fdaa0eb563c7cf8d4b1f3e3524839882923f6516483a8f37245a3ce4b398c691e7631f463c96c0ad7748bc7a48f3924625aeab70cfb51e723ea4b39931d18d25b82b78d61526865afeb3294ff2d7d52de7f094b72391386664f8e192de15b767da96dcae0706ac0aa57019f8a3f4ca338c92adff23fc8ce92e10b0e191c9f3952912195bf68d191a51fb1532e02594caadf71ec496e54dba9b62402b7cc2b12da15bde4868ca128c2563a7dbcfb72b7d529648987f329495bd638292651e024ac44c0927aade74fccac752e99cce246273dce4723e939de7898e771cf64ba2b78cc892b1d5bbe98e96e1adc25aba915c90b17d25984598966f120656bc5a58fcd2cd62ee484392152406599c98d8fb72b7e2c5c5968b471f9659b45da9085242648acb349481240a41f49118c732622582479c967318d25abc63e923119323d247b2923b263a3ea47da923d15322a5c29485252d2d4cfe99f84daad1f5a3c7d456eda45e2cb491a8b472d262ec2b6dd6db22f55b86b7092309f4745d47d18f12a7ef298c53280d327ed3d5e3bc8f56add723ec9e480c328355ba60ad8f149d6f2fac75b56e79fc243428d4c8fb009246a494a56e59bda) (q (ReplayFast.packedGroup 6 0x3e449d090592d32389c8ae8e2307660eb4833928f1566322400f918d1c053f5647d890b288a4ab4b7191e5019e5cac92491470d2e5922829d2cb1fee09cc486827b121609fc41b83bb1dfe414c9d091c5256a0c6c36e91e5249146de8db8fd49cd339a47ea5165a2ca3f52982d3051fa9425e0ef890511de0764481904511f6251c13f81df120a23bc13d890b04e624346e2929504da240484b90b525320c6c16280c71f1a52bc9b192cb220636cc47c8ff722ba4bacb7e839b204150ae30c962720055876b0e8902a7172ea47de8dfd1772421c5a58b5724162ed484292192406481490e9223263651146898fb7162e2cb45a39693176248d490d938b28554d7e3fa935ea32f1d7c4068f7c9f4b4d1c7e88fa51a2e465c8c957078d2e49aab11c8970cc640a2b26c65f25cd56e67a491672ced52de4868793203d540eac39064ac3f0adcafe5683a22a5a0a7a7c75f121554ce1ee9527288a54cc7f28329112e3d3aa84cff7119645fab89d2e1100258e4b895479a8f248da94dc8f90b0e4a6a944cdaf0b8d37fe8e6890a9bfb2d2cb375245962e3d32b12c2b12c4954a62bf89131fc63ffc9af54b190e61fd440094b0ab97572c4894e51a3da227445c4fcd859249a28f6d1ed11fd5bfe44f88b89c9b31ac909922f19025a6cb428f6318ce3932b75d5052d3d3c766ea8f869e8f4d1c7a353fb92023bac9fd5445a88a23d40ef8904add32cfc59e95812dd1430623a91eda07a16242bf900324c2172281ec5c723364982a22c1e32889599623a88090b8d4eaeaa48f8cae0b23fc2488ef4a9632404a588f16a06f532c486540f94c62994ae0940e9d2f31d46368c811ec631a474b9036a783508447f51979a2a4d148cb4ef59dea23faa22c1df288a4f0447d5445a7825114b82972712015c16b8281d9288a4eac47f9665207a47b4b0b890d015252a48608f1d023e052c0a69636a3db5114b32903d27565c1447f81d9218202a4aff91ed2dd64f240d781a51fae3e342b486632dfe3d6cb7e50c1a1823f328f6d4452cca47b43318f8ca3db4eacb8280a9295247b41ad83651e2a4194b32836b12ae452caff903d212e3f847c6814902a6440c96591bb252a3fdc063917f1c3e43847288e5d1cbe5354a9492451bfa37fc94451eda88a59948f686631f1947b681e890b101a3f5c48593ab015240f47f088ff288a59948f6890d0f0e54a437c95091f1a191cb0f94a30b82540a8f6d705288a4eacb32903d121615bc2af80a92c2657fca548f1d1fc247b48dd9295035e06947c694b7107256e470f9042ab73242c47f838d29ca419cadc88f92b624b94237959ca96f52dc8e651edacca15bc2af890b27565c1447f903d288a49bc02491ed11f209fc3d8970d20a222dc41c964d28fe3cc495b8f152c4656c48334f1d91fe511481e90c12cca076478e8fcd922a198c44b95e51ed24b7441c8fcc9e3b4eacb8280a9288a599481e88ff2e4e2404a548fe11e3a36bc08e811f28424b948ce919b11f217647ad97072dea5bac8d191a523e220dc8328fc10cc65bec7b451f1a3e24d547e056f591fe4b942ec96f523de20e49ae4f1dae0a511481e93ab2e4e240405494a91fc23c749b6836f12154db61b588070e0a49941b7836506b63c5479988ff2596414c9b6919aa3db01248f6918723513c76b8295ff24e64eaca229665207a23fcb93890103b202a47f08f1d1216510c02c96eb27925c0c0d781a51fae3e34b6396e71c4e15a4b7f96631fb658aa78ec0a9288a599481e93ab2e0a23fcb9389012bfe201c932839d1e3a24343c395291ed254248709295035e06947ef4f1d8e0a40f49d5970511fe02a4a229727120257fc4038fe11e3a0f0cb1197031e6201248f688f90d3a161c9ae4f1da7565c1447f80a9288a40f4b9389012bfe201c93287051fc23c741eb82712e0649bc02491ed24f623e434e8f01204e5c32b81d70325293c769d597051e3a02a4a2297271202584c84b817527de4f9c8a1941b278e4f2411d9307234e51040639288a7df3f5c9d59705015240f47f094452cca5c9c48095ff100e1c149f7902f1072584c0ec94a90abe15bc8d492952c0a06bc0d294411f1a5b1c0549605237659942b483cb24e64eac81e8fe111fe51148bf8e1f21c25354a9482bd2bf2598ca0951a991fe49bc024927b11f251fcb86502f917e438481753efa9ca419c9f788f8aac724040619562ab3b51fc95b4f3b9e765672a54c11729515c16b8288fe9f9b1eaca2e5705a88a549cb828fcc9deb46749708ef5204d40be9d594452cca40f49e088fb0152411448088bf113a57c4a149417205e3f8484b88fb122a24340bd8175077a0f2c1e18fc1235223e48f7941b2dd64f249468309060e5062b82d4452cca40f40ef90452a4e10141ed93ab266a505c7c689152206564c7ef547fa8fe1aac81351bba37623ea8f7c8ff12165bd48f79704adeb242c3f796f4a07b4eac489836b03be5114b32972520ea3e3448089152a92440cb4492a71c0253047f293350c8e39fc81e8e21128e3f6c970566583be241281bd457241943063c1883b116d57262359292a757077c9d59445208a5722b31c913100e4b2c2c388f91072598ca14878711621ec4486883700e60f2c1e18eff251e4304813903725b5598e489880725963fdc45d90e1077a3f7a9d5c1df12095ade73a96b6a36f) (ReplayFast.packedGroup 6 0x48bc919923b2322570cb8694550b0e458493094632b89578ea408f63120623fc634958f18fa322c64c917518f2318c62e8c5b2b32578c75186b91f8654442c492e4a08b077c61081d917d22ea49028b5711fe240cad78f59177248a4911969926825b649228b4b24162ed490f921524064c4458b923d15665b545978b472d262ec491092132d3652047b1944520e2344cb04968518d25abc63e9231193245d47a48c792476318c83a9190a73f4e5ca5e8913288a0afc639890b058a29f40f188e3122a23cc1b595612d324d046c18d7322ca4c6483891b703be30840ec8be9175248145ab88ff120656bc7ac8bb92452488c6898bc3210e48549019311273e243464f930b260e41147928dfb2b863dbcb6c9167248a2c5c5978b4b2c12482cb428bb5210a484cb4d94812d4a31a475396af1c7a48c455995651e9141165e1939703be511498194bd12260b149918e8d14fa0afc0f188e3122a23cc1b595612d3241c46b98d83236e30840ec89471a262ea48a38fdd222a411496f91032b264e82822c8ff18e62fa49028b57120656bc7ac8bb92452488c843921524064c4448593410ac615ac5598fb7248a2c5c5a5920b176a4214909969b1c4a5a14b048b2f2daa48f453296c90d221e348224e2591fe563cb4b8c890ba23894b0192e0a73f52f448988f306d6238c48a8947288a0bc4139965b209e56547fc910706060c047c190a903fa4e7ca6e8dcb0ac64aea8bed17d20ea544424292e0a0eb317462d86ad11fe240c35c95111a264834b8695c2aa6709cc64f5389a6ea478ca5e8913288a078c471891511e60dacab083dd2d324d046c18d7320e246dc0ef8c2103b22fa45d4920516ae23fc48195af1eb22ee491492231a26431cb448ff721ee55244808bc10aba158c2b59155210e530cb718ab3242a243464f8f111f6e480c983914f2b86491458b913d16965b549058b2f176a5824842968524265a6c6368c69242e320cb57958f2462322c64493891e921b1c91d914d23224b3427d8a7ca3c752f4489944511f653d48f1890d260e23e29bad4bd1226076448181df288a4dd4b9389012a663e3483a93ab2206245498a94c52bfe479c0c182b51ff244541d993a0a98b5114a5e81d91206244c47f81df2e4e4eac7c69103262a452c4809527032a0f6c20694b31f060c8c93c827b29894c5648088ff1226431c95382bf264606541ed890b1f0649e440187f71f863f9293cc5c90b8e1624a11553383be07644819727120252f4489894711f60b1495695332bfe06bc89d553391f652f448981d91206251c16292ad018654ca9bad4bd12260daca5e891303b2240c0ef8f8d20ea4eacb929103254e24040ca83db1f0604ac99a917ea5534aa478a4e3591e622fa9dcc8e3207d3c2e40485c69c874b5c72191e6ad8f2454a5e891307ca5b1c953504589e241128c4c5bd0b6e4abab63c915297a244ca2291152d8e3fe2741c915030606048328e829cf7403ca898e7aad2f242ca408f6318e631a4ac78c7d27123264b4b56c787664aca6e2d4bd12260f641ee9527288a23ec16294372dc65a3448a554384e6550ca0b8914ac1744547e05331a662244a93ec80924fa4dfa822c4f924b552f60f194bca86f50dc47d535f93424d7a7bec8dd1ef955968c8923aad07240c0c481872d0538f678984c11c79425e88a92eaa7eb4fd447c54bd83be0764482890311de52f448a86631f1952ee481956d2b3252ec78954bd83be23fcb3e94bd288a425c98181df03b2240c48288ef128e23ecab292ad0186411448054bda76e09fc0ef81d912062414477827b04e641140ec8903212e242c3af8a7f0ea21d14a5e934111f6077c48288ef11fe2434b05944526065b8c7af96d9128e42d480d92ad1e263c9464f907112022f0cb9582ed1b8a3e34b6385c92312171c88188f91b5e162478593b92a9221f4a99900b117e107ca558e3521c245fa9dcc1df184207645f48ba916ae23fc48195af164a3ea45a5920b176a4214909969b120a171c2c48daf23c21724b638c73240a3d645dc92292446421c90a920326225114176890b11de251c6c18d131ae246dc9dc952726ea59240d58697161a49e458b8f09165a3c5ca829314a773436c9dc95a29e1723bc41b8f031e163f0c8e288bf11764dd4af38fda9b8b23fc486890b1fd223e4246929aa12f425c0ef88ff1b8a59f40ef81d9120624144778947288a23ecab2904511f6240406193c9101a242a8e6d65b1bf623ec48095632532441c0a18e2c9b8b4edc84bc1df11fe59f484b54af9fee5524965509783be241447781d91206411484b944511f655946fd81df295e241447789471202558c94c81830186406c9e492ad12160b146e291cd2602171a6e2cdc50256051c0a186fb2a2e540c1e754af83be23fcb3e9097288a2434178832303be241447781d9120623ecab282c525963fdc7c690452206536a7eac8fb1202558c94c813f2c25425e0ef88ff2cfa077c4828273121a23bc13d827f03b2240c4a388fb1f1a41148818901212e552416294db2a663f5284bc8fb03be2414477909711fe07644819045120209fca22827b04e62434a5788f91f1a440c9b18b2514fe327c639890b20e256bc5f48c2116ae251c6c18d13175235c48e692cb2a4e20e47fb94ab2c1e536c6d7857f20a646dc7ea82ad06360c7c15b90431b66)))) (q (q (ReplayFast.packedGroup 6 0xaac16282b5057e4c8c74688fb14fa242c63991550ac615ac8be8ab31cde48aaaffc8ff26ea478c4718dc52d8e24040ec89030cbe52f448995ff2bba49cc485962723ca47b2a7ad2732c4d5b1e48a94bd12260f94aff92a723ce060c0c082b51fba5b1c21293529b8b478c592944503c64dd4471891520e223cca5e8d731b0646dc0ec890303be30845ab88ff1226344c5d4952707b60f746e289011782197c8a792df29ea45542ae85630ad62acc7ed82ab058a0afc53e890b18e648ac737917c9fb7077c61081d917d22ea45ab88ff120656bc7ac8bb9210e485490192052452488c592914f1f7a2d2c9058bb5210a484cb4d8c6d242e511448a9071297a35cc0f18d83236e251c4898d132986243464f930711f23f6c485913706d209ec07f8101218e4fc41928a971f0e570c21d8437086a4d0400a913d07aa3edcb438fb51ca62cb464496092cf53f6e47f81e3288a5b8c0ec8903128e52f448991e523da39447738eeb26f250a4b0e8fdb01de4d32a7ac1df184207645f48ba916ae23fc48195af1eb22ee46e28bc1210e485490192052452488c5928901229e3ef45a5920b176a4214909969b18da485ca5e891307ba51140f188e3122a41c44798d731b0646dc68988fb14fe0b14a7a96e32376243464f940f20364c1c98d88f92db25c2c58b890b18e62cb48f68ee72dd53716a5e8913288a371415f8c7303be30840ec8be9175248145ab88ff120656bc7ac8bb92452488c59283db2646242c16288fb21523ef45a5920b176a487c90a920326224c0c74683dd05565a649a08a7d03c6238c48a83e520e223cc6b98d83236e344c7fc91550cbe5b6491e92df162e158c2b58b2d15662d1cb6a9693263a2ec491d92212466484c917969b2d0a520463496af1ec631f49188c9922ea40d463c8c6320ea4c1cae194549ff352f448994451b8a0afc63981df184207645f48ba9240a2d5c47f89032b5e3d645dc922924462c941ed932312160b1447d90a91f7a2d2c9058bb5243e4854901931126063a341ee82ab2d324d040f188e3122a0f940ca952720e223cc6b98d83236e344c5e1908524265a6ca408ff9121a327c86a92df21fe440c8658f832aa249e43c688030fee3f0c45c50d597d22d5c47f89032b5e3ef45a5920b176a4214909969b18e648147ac8bb92452488c90f921524064c4448585630ad62acc7db8b17165a5824b42958f2d2e322ca8285d125c24b9436b86d521a93fe60ef8c2103b22fa45d48b5711fe240cad78fbd1696482c5da908524265a6c9a08a7d11f651140f188e3122a41c447994bd1ae6360c8db89131a2609ccaca8ff91ede5b6491e8b17165a5824b428c692d5e48c47a4923b263a5b548b38ab32bea570a854cb0d28e6200c93c4dc5a97a244c471891507ca431c1b4890b22960f6c59281d9120623fc4a3944529863714b7191e5121a327c7fa92790b921624854865f23da186cb1350a9961a52f448983dd1ede078c471891507ca0654a22907111e635cc6c191b711fe076448195af03be30845ab8d1317522f0c7c190a92206497496f8a7d0ac615ac559922b271654147c051e383c64dd447994bd1ae6360c47191b7122a076448188ff03be244c1b5956123c657fcb69933125ae4a9ca96927311f629f44858c73056a3fdc87b954907ca444cb1396310aba15ac4808bc122da455427b84e31e3616f42db914f25ca4114b539510a2fb077c61081d917d22ea49028b5711fe240cad78f59177248a49119087242a480c988969926822acc7db923d1f6a3d345a5920b176a4214909969b29023d8ca2290711a262cb4b04968518d25abc63e9231193245d47a48c792476318c98e8c5d18b65b5490386ad22f9478ea5e8913288a078c9ba88e3122a23cc1b5956120e235cc6c191b703be30840ec8be9175248145ab88ff120656bc7ac8bb92452488c4a38d1307ba5a649a091e327124c0c16282bf14fa242c63993231d1a4e7c4808bc122aa197c8a79087247a5b6496f9215248a2c5c2b1856b24062d2c55990452622482cb6a9307176a2cbc842960924265a14b4d8c6929025abc9188f4924764644ae191471fba3fe4a998e24a73f4e5c8f181df288a4c0ca5e8913058a4c8c74682bf18e6242c53e840303c6238c48a88f306d655841ee969926820f6c0ca95271b0635cc8b2931920e246dc61081d917d22ea49028b5711fe240cad78f59177248a49118d13273e455432f923d2db24b7c9228b170ac615ac5a58ab324165b545da8b2f243e2d1c90a969324062ec4988922124265a6ca408f632bc64c2c98394551e4a570c8c8923b246648bcb428c69290e31f47898c9922ea1e3463c88b918c6227462e8c5b2b323f8c35686b92cbd515647f81df184207645f48ba916ae240cad794bd122651141628a7d2d324d04b6c92451696482c5da8b17247a2accb6a8b2f168e5a4c5d8922124265a6c15f8c73240a3d645dc92292446487c90a92032622245483889471a26451c7ee8ff904e609f41368c9f1c4a5a14917923324764644ae881fd03fe5ac2af1c1df184207645f48ba916ae23fc48195af272e52f4489944506d655841ee969926825b649228b4b24162ed458b923d15665b545978b472d262ec491092132d3648147ac8bb92452488c90f921524064c44a939071128e344c4868ca105e209cc7fc95e32d0a) (ReplayFast.packedGroup 6 0x484cb4d958f2d0a48bcb048e63178648f4b038a7ea45723fca6c8e3107b2596447e95272456440c1098de9039256240f2891503d2079c9938f5102c236e410383e51b82431c16288fb0ac649526e0c8ef1f1948ae47f94d907b23774a59890d032a596447e83dd2a4e48ac6e093d91202437c82f81d5122a238c7b5972591c640e447d925d04e60b841915623acb223f42b48273203140e6b2c903911f948ae6ee8de1032a0674201922b1f054f6648183d91bba23fca6c94b3121a0654b2c88fd2a4e37047c190df1fee552448a88e3112e4f64b118e8528521e4476a54d98bb65362915d65911fa4c0c99182c52aee23ec26f856309d2139caff84c11e263cb47ee92f1039a148c48185db113e54326e0cdc104e6549c91590c711de5c94191522b87b223fc0cc8dc104e637840ce965911fa549c9158deb1cde5b740ad92a3211937ae6f58de5201d3706b2c88fd0ad223d47eb94d72b195b760cc819d07b2549c139903f122a48ac73796dd1b8244c41924e6f91fe09cc6f089030bb639bc7ad92e0adbb1014a9383d904e640fc48a956107ba43cc7888de1032a06740e6815925e236a4b6e522bacb223f4a3690f49cdf596447e903f122a5c9c10b946d064a43d4898c437201d5c9eb2c88fd2e4e23cc75f832304b244c2b6ec3d92a4e09cc81f96fd122944c68de92ceadfb0c9418196fca07f596447e88e3207e0754a3693d9120559d66369674ab13240c33189032cb223f447193d9112e4b7429a92d8a25723bcb935607acb223f42b194bca96723fcb2c88fd09224b8286fd0df12014ff647f917f2d0e4194200957f1caa4b841ea849127f9516e2bf858928b55bf6a74891706020c92a3ec2c5222a51f4aa7560583aa2412a71d5272e49454e8a994e307a13b569ad900706513b367668f131daa5462766cec31d9a4a12b08c36b22c537fe98182c5058237fab8ecf09211540ce80d85052169530e234805311f14d2e08e8154a3d323ec8d6957112164c0c23a9292a7bb58cc30956abad563f5a92ad10324a95b8e53e88fb246a48cc5e1923b22aa5a3eb47931cab7311a423a88f91216014c7b8526d968e5b5459756c391f2048cb615659acb2242c93689131b8a56e447a96e301524f743fa880123d207649ae8902acb337149368913107a56e447a9658a3d337142c288fea7bb244c41e909527ba47a49a590b4a3cb18545e050c3a396242a936d5b911ea49b40ef8f8ca4cf0b24933526da4da197c0ec8902a4db37149368f5b218549b693696e32b7223d447f8dc506d6452c8bb8369121647942039103298602a4819890303ae5c74b0850339b8a5b8c88188ff24da56e447a836b229645dc1b4890b23ca101c81980a92036581415e915f0cc65bf42b481df1fad49b6b7195b911ea530c054926d1206075c7eb85692966581ab08d607057a0ac48af81dd05ce5842936d6e31b8a552416281a1083d457ea6d8f10a98756e447a94c303be3f5aa61d6331b8957ae44e889f2bd540ceadc88f503be40ca7bfc90b009e08749ce56e391f656e447a81df206556e60f195b92296371447f96e312263dfc41e88ef260652cca619023121a23ec054930711f23b5c85a56e391fe3714adc914b06d20dac485917726464792af2ced12115398e91a9233178648ec8a78e62a39b4734aa755b9ab72371447f85852bca23bc47189132bde2454162952707ba4414ab096e3218e24047888ff722be55242fa916d0c265a54936515f83b2240aaf2c8ff1b8a56e4af2883d296657b4485880d22be530c191890d04fe371441e912b101a02a49da91772b1244c47f4901d253723e4246929aab13077cb3e515fa6060b147bf55e5ab7237140d095eeab7356e448988fb11fe077cb3e55b9ab72076448155b99b8a23fc2c288fb2d2a56e430985f5120257948af81a1083d457e47d88ff2b7237142c296950c2617d448095e52bfe457c0d092a6ab73371447d96952c6657fca2255e587ca579448a4ebf9d7e0c929abc12326d30e349b44fb99f7a59cc5dc9087242a480c902921d24462d2c9058bb5210a484cb4d8c6d242e4d0489e8fb9162e2cb45a39693176248d4917968518d2563c64196af26ae48c4a1a95b8aa0b3d645dc9087242a3ea45a5920b176a42149098f3f240a41f479a969b18da485c7da8b2d168e5a4c5d89235245e5a14634958f19065abca8292312b125b728becd73236d5bb6b428b172dd93a36981932322b157fe981932325255b1ea498f14a8f319847c65375a6ea23eaa40c8fb20364a62785c2bf26463c2c485531f921a4fcc6509693176e421490c920326222ec491a9213263e5a6cb4294812de631a464b93171f8a48eca3c5375a50a261c86b5445aa4e20f496b4f91aa923e428f1c0bf01923c42b92d429085e22da6e2cdc503be24129d5c8971fc94f7e486848d27bd52f632f92de9b8b37146d781d9120652f448993ab2e4a0afc991890b0b8e200c3fb935cae4b37140cc8daf297a244c98992d6a75737140cc81d9120623fc0ef94bd022e047cb0b890d27562404b9288f311c62454ae5827320a14eae6e2819903b2240c0ef94bd12264eac1b592a6a7570f949d588e3122937166e291e3164a51140f1937511c6245483888f3297a35cc6c191b703b2240c0ef8c2116ae23fc4898d1317525b1c4808bc10cbe453c96f95ff2606)) (q (ReplayFast.packedGroup 6 0x44c461083dd2756245413990f3281e40e48a788ff20e2344cb2c8ab107b64d047db9245162e2d2c9058bb5210a484c79f95832d365b546369675165e485c5a39693176248d491796851ba231a459296eeab072454b2c88fd227a48f4ac18a7f1e22158caf983e325be440cae851319ed643d41399039275624540ea8217064a240c718913111de5562898d131218d560eb2c913d247a570caf98a7e9ba34eac48a8f6b21ea09cc16290f303320674b2c88fd07ba0f6cb2d836b1ba223bcab094911e223c548de8f5d91f2012400a908c9ba309cc81c95591ba23f5c0ea89030cbe1a3a87ad03907b2549c87a88f304e63744a6b958d1fad3dae1ec965911fa549c3c595f0a073596447e90392206084c7b588f51eb93dae0ce8f6b2b0623ec16292acab0740e410991032cb223f42b192de9ed74eac48a965911fa240481c821322060f74139933511f6158c96f5335858a43cc92e5039832a4eac48a890107ca432c1ec965911fa549c81c81d512064cd447a8f6aa66b24541f283d92cb223f41ee9527266a23bc139959525da560c863533587b2596447e83dd2a4e22dc13992ed28d940e613981952756245448083e52196596447e83dd20724cd497690c721e623bc6ee4e35acb6441a976c2c511f6158c98193232bfe55dc2609550a66b596447e878b11ea556281cd14b081a0dac1b4890b207223faac1c3691216596447e939324ba23ec2b1847521ae55dc25a90f90f025bfa81cc1952756245448083e51f06432c1ee83db207223d4879925d11f611d493c5039a756245448083e5032a432cb2c88fd07ba40e447d925d21e61e2cac190e105f23f629d5c3d92a4e596447e88e3116e1e4c48682731ba24eac334868ea7570f64a93965911fa238c45b8793121a09cc6e893ab120607546dd819507ba4b74881965911fa549c47188b70f2624343c5827329c64cd49768e350556384c1954e35aa4e596447e88e3116e1e4c486878b04e6538c71a84031c420c9a6e8d65911fa158c6e8946c9c6b09ccb2c946d11f9395624484bd21d1377692e903911f54eae47193aa9b770f64a938dbb11e65ca487a890d1bba4eac48181d504e63954162903911f53956b2c946d11f937761ed8ddd1caa549c1ec8dbb1c6a43846f4968712293956a9388ff07b236ec47994e32e52243472a8e612afe5c3447c8273223936ee6dd952707b20f6c6ee88ff1bd20654b2c88fd07ba4ff4844890d2966176cabf954312063c5433481d51c9624047b590391ba25c92a59d52707b2596447e93fd211224341ed8ddd296637a472d89152c6e085c72f81cf2b11396ea9383d92cb223f49fe9089121a36ec1ed8ddd296637a40ca86691cb638a413983d49c5323fc1ed838925ca3f9478a88931e623f8a72dce5b1c523c5272fc91520ca5a1c72a827307a94ff66dd83db1bba23fc6f4965911fa238c34089152a8656240e793fcaa8724542ed957f1206073cb434dbb87b6377447f8de92cb223f46dd85db120607540e78f8d11c64ff448a4dbbaa4e0f641ed8ddd2966596447e93271b7624340ea82172c6e240c48a88e32a8536ee6f48ddd07b20f6cac481cf1b76245447192f29b77596447e952725c24ff447192dd0a8222da993c8ff09224b82ac4cde91bba0f64b2c88fd07b6549c0f2958903d224549938dbb1cbe4ff26f4c8ff296637741ec96592a4e440c1098de90392079448181e903ce176c9938f511b76059472f8e5b1caa36e4102820707ca3904a2683d52b124c82a26d65911fa23cca264e419b82431aa26d0f525c2150496e54b3a9665134881821325bd51361ed8ddd289a10041ec95271c823f7c9a988ff2afe5a34b119588ad1b0754b464e419cbe4d4ab46d68d1205588ea5984011bba06541ed81d5039e588c78a8e451c823e0c9dc8fdeac47073c2008e5b2d563f7aa59c3d92cb223f42b188fb081a06749568ddd07ba549c47f93531cbe55fc72a94b3121a09ccb11946d018643d44808da9207e240c0e4949c9b5323fcb2c88fd081a176ca59890d04e651b47184de1ac8a48f2915c5190a7243e49485729acb223f44799728a9d325b4a748303065137766ee81a1175206540cc819d07b2596447e83dd2a4e23fca6c94b3121a48ac206840f080235cc6f081d50426240c7c18e3104e651b2718c40d07b2549c1b5836912164ed47284de1a2962d5c47f94d9167e3d645dc8ddd296632844868b0d1bc24814b2c88fd1562360c6108e311f0636a447188f511e6245468991b704e641c41b58369164a242c6398fbd223e2d2ca4a908d24163ebcb258bb51f6e171c2e4921f162e16242cf85a3243a2cb48019223168e4b84b49848709062ec4910921924064c449e192df0ab6158c2a08533255a40648bc88fb14fe394454c95c11d6d4f0e32f86670c4e2fac8518bc12d3e322c3678c889b53452cb2c88fd1f1a197c334890320aa24540e7815902ae23ec7ec90b5255a0c0c1808da92786245c485804500aa5482718c8ff29b22cfc5ab8ddd161a38c4b2c88fd1562360c8818de90392240cac481e528ea07a40f39341264e3d447db8161162e49146db8db91b6a2d2c103946124162ed47c68c2117d23d645dc921f242a480c902922924462454b2c88fd120651d455888f511e6344c8db827320e20dac1b490f3164a31cca758b2d26222d1cb498bb12442) (q (ReplayFast.packedGroup 6 0x3d8425f9567120625640d14e7d8e8e139cabb4ebb91fe36bc47d8ff51d76596447e8daf1cfa42644868f0b11f6559cadc91db25ad39f647d8daf1fea596447e8e7d2d8a42844864e7d91f63aec6d78ff52be623e4093811b2cb223f42b195670b8e4674248890d04e639f4b558fd7122a220483283d50712572a73ecebb1b5e173447d8ff52ace596447e85630b8e3b1c8ce85431dfa39f40f081d5116e22ec4818ef11f8539f6ab3888125ae0afc485880326ba07544814ec7abfe4a4c44292d69d6714e486b8eb3252557ce47d965911fa158caf98489097a11a4a8590e921ae3ace7598ec69d7736bc47d965911fa158c08e88ff11f24ea424484bd21d211a486b92931d763b1e7638e7ca2a7454c88e50cfa19e23faad2c8fd258250748da501f86d657ba70cd5cf11f1460e47e8793230537ce6f98dfb27c60b8470c551faa3e068a6e8c2e105d24744788818d0345551e6e781a2a5ef1e4c97b527f8e12121c93f5715ae2a4c629cad3af2729557648089152aba432a76fc8fd0f22130494f507f91fa1e0483f4f5591f6158c7aa5709899e5c22b41d11b122a5574480865f2d05525ea14878b0f2648fc4864dbb8f160b1491f53ab84e60f5aaaec1812ab9521647d914500b252127b5d0e111fa1e4c9938e911cd9559e1ec965911fa559c2b195271ed624343c993ab122a36ec1ee949712160da447f93271d22422424888b911de4384ab08e6ca74f23f424593a6a92f3dac48694972cb223f4748d3271d224282a4bc3d92cb223f4ab385631ed624343c993ab1b760f74a9388ff264e124445c94971dbe438471e8f2b1cd93c36486879311723c34aa391489c6323f47558eaf096a5462ab3c8ff27562454a9383d9033a3dac48688fb058a559c7188dd107ca240413d890b04fe596447e8793092222e4892926b203e3c34349963911f223ec85a92612b493746b2c88fd0f26431c47788b6ae531d443a2947a9c6338c41ec8d832756549c7b5890d2e52103c6b991b706d62c94ab383b3080209ec485827f07ba596447e8dd10f2624546dd8b3d03422ea40ce890317d6075447f8b5718421244af888b9224a49ac68990e11e1a1a4c9599459281d38c61ec965907ba23f49d595271ed62434ab383b3080224543c9819d1c62240471d92b321c222e271dc8fb058a0be4b684e319ed62434b2c88fd0f2638c2ab3c8fb058a549c1ec8f6b121a596447e8793275624540ce83dd07b622e48709567184238ec5878b0d207641948a789011f820be4a1b4e3baa4e0f647b5890d2e5238ec1b58b2506d210046c193ab2cb223f43c9955911de35cc8db88b921c257c468983dd1ba224546dd8b3d03422ea40ce8e33076a4acc47e890d0f2622e45ab9327281e2fac3298be8aacf0f64b2c88fd2a4e3dac486879311724384aac95f1275624546dd83dd03aa1a0c47f93272ace240c24885d31cd938ce71988fea81f2ac49a08fb7248a37f45dc8b4b162e2cb45a38fcb176a487c90a92032d262ec491092132d3659d46399205243a488c98888fb058a29fc83882f9281e48f4b6a8e63263a48bc91d968518d25abc9188f492da22f02719d52707b23dac48697291c760da4485836b0802452c9d5965911fa1e4c45c90e12be223ec16283dd122a36ec0ca8199033a12448a48f0d21423f8c71983ab25660be4b688fe70b4a2402719c9151c660f4447d8325255a44542208dcd29b64bbc2d38fe69c7723ec16283d92cb223f47b5890d0f26556447793ab122a441448095612a4e22e471d88ff264e42848de8f0f0b1223e48018e911e1e596447e8f6b121a124487088fb0f264eac6dd819d07ba39b4b85903321ca172271dc8fb058a0674b2c88fd237a38ec47c4e6d9e1e23f4a4b92a11dc6194473689031f3a43c445488ab26664ce42f18e710a5947663c891d89ed70f64b2c8ab107ba23f49d58f6b1ba24d047db90f5122a41c468990391b762cf40d08ba9240a360ca93914f248a2d2c6fe8bb9162e4cd447d8a7d0ac6455491e96d5165e2d1c7e58bb5243e4874895841126060afc99195ff1ae657d46399577098246dc8948f2d0f023f74ae191911f922ec491092191e6a581c0ea96ff1205581eb2c88fd0ac63084b0392df24062fac315931124262f045ab969b246a48ecb3a96baa25740e499a88fb22aa0f64b2c88fd0ac629f48a783dd27563dac6e890f504e623fc48a90711a2636ec59e81a117522ac46c183db21e644ac89895f3184259f4b0392df1ae62fac88191b716ae48ccae194712ba148ce9a08fb7248a37f45dc8b4b162e48f4b6a8b2f168e3f2c5da921f242a480c902921d24465a4c5d8922124265a6c63692172cea464491d9233245e5a1463496af24623d2481a8bc12dae2c92895d65904e651b447e53359ed609cc162933528520c8a99acf6b058a40e41ee83d92cb223f49d58dd121ea23fc48a819d1b06549c898933517822d5c8958beb2b0646dc6b988ef116d44ae7b582c5226240e487a8273275624540cc819d07ba44acb03947d06464ab47188dcd218e3afc12d9726a66b09cc16290f32cb223f499a8ddd220a0dacb77862725be158cb684dddacfa4ab2b77c3e5220a53ec8a5890b0b92406c23a92969ba3245454b94752b9a240c17e83e3039607447ec558383422ea4902907d1b762cf47ac8bb9210e485479a8f6b058a) (ReplayFast.packedGroup 6 0x4b2aa02cf612b4e590c3a489031f86215ca02558791fa58f47b09616aa9b3aec47788fb2cfa05e4b2c88fd2112243445f82732be6553447c890b023a0dbc027821d02aa4e8c98193b721a23becac383892e263d6c825500da526403487f4f399e723c5a85ed0bd121937469188f3728ea2faa86ec90b08a64374a7e523f858a48fa716d5272ace40c2b76cc73240a41f49118fa91bfa2ee4843921524064c445a5920b176a4214909969b2cea3d8c78b94592dda3d528c7c75f231d41468288e2d2309448647d9659224152de13f8273296d48fe20f900f1cf6544caa29015247e391c78a8e111ba144ae4899567203d500e42988391076214442794031ffb3fdc41e890102fe23bc7fe8f8310de20e4a93965911fa44ac24488f92d563a540939422ad5705fc0d181d5015e5aaa895c901107a05fc47795272cb223f489581a303aa5aac05791bd11f1500eb2c88fd1206198c8138897280544ae6d7919ca66b1a3c7eb86492b1940e6a05811d2c8542c6858818126a543d63a0874d28f541ae8358ee3217139c68a79457964a515aac0d58111fd3fb67f688feab8f243465095c6a79b1e2c9e653c595324f1454b533990761e4445b5333ad5a3e7aa0ec751283943c64ad81a29f3b23ec7ea8e82ad5b31ac6318c812d595a26489836b2d11439663f8c7d2a46318a80fd01f122538ce7e99236ae4341c4b908914a5db23f4969878525d955e6489945f2af23c529a7c91305624d3aaebd6592bad5216160826f29093f061b596189c771914481540f920651d4ad796e09fab23ec6fd80a11fa9458e17582e32e55473647d82732399585e47f96172c863c2c481554b9202552c8b188ef281d41de1c79076a81f240448281f102f24aaaae5cab111fa46448de95c2a3430be48d0554baa960dac4894f919192230c830554b91de24140bc890111de24140f892aaa5db23f4789877b2a31458e8b189129eab242c63995991f355a3e9a08fb71f522d2c9058b17165a2d1cb498bb7210a48845e08bb3247651acb47555784f60b04a4256e197d24d047db8fa91bfa2d2c9058bbb162e2cb45a39693176e487c90a9203261248a49118bb12442484cb4d8c6d242e59d44808bc328d6582491e96e09ceb3fbc47f54f5a6f223fc7f19048a187244c42d874525494bee90791b6a67f4cfc97d5401a802244a741c2732a9d5af6918922d2d793eee489946d0f024c0c9b952e78cc64b9a92ac913250a4ebc314883b2061569e25a95a6a99f11d4a6756b7a5965adcabb536591d24d928e7cdf51c0a44b2a9fd53f11f94ede48990d1276e473ab55d65911fa415447d51dba4e617d40d156df878a0c92a2bd31b1f6e3ea45a5920b176a4214909969b162e2cb45a39693176248d4917968518d23d645dc9087242a480c9029229244631b490b96751ec6515cb5795cd2dbd550676f9540aa7f46d4a9f54bd910654b284cc5e725b13aee75d9567213223fc2c294bd23b6590a99dd33b1f31476e47d965911fa158c47f91db1fae57cc47c8f612bfe58f448682732d55476e0ea94bcad57559c47788e311ea479c48a83e321e65642a5ed09911fe161447d965911fa158c48194bd2d56476c7b095fea97b240ca5e88ff2be623e484c85890b0a3aec47d965911fa158cab3868124aa2434b1e8793264e12447b084b50982409c83f92a103463c4c3258fbb29563a0a92ac903297a1a0447f88f511de23ecb2c88fd0ac63b1448a95f311f242642c28ebb2ace09cc92a90c323ce4b5cab890f307c60da4ac8890b034653d486050c3920652f4340909911fe161475d88fb2cb223f42b1956726064c8caff90c31cea3d8426095571ea94956a5e88ff2be623e4add95cf11de23ecb2c88fd0ac63b1448a9567120249541f2924d25da5572a5ec8fb2cb223f42b188ff1d8a2454af988f92132161475d95670d1e535c48094bd1ea6552c7b084b50982068c78981831e563c2c48682732b9e44547888f912b2a4384af44f0ba64e191c8ae554b91f6596447e85630d1e5524ab395ff2a96107c8738369121552f647d965911fa078482a4ec58cc6238c3474e838306559c47788e3122a0f9471a91e72b6e4d4c15a8fdd084a3a0a7aad65911fa23ec32f91c722523c4c7aa8ec50c815aae75d88fb2cb223f42b1956723b65aac7eb92df297a0ad448a88ef12023c2c1b08e34a3b723ecb2c88fd0ac6559c7eb92df11de55248f350df8b12549284cc8fb2cb223f484c932308ea242c1b495b921422432707d4290f160cac9438e0f1c3a5642b41c8ef10fa22da861d65911fa55dc7aa8617238d426684c890d2cb2428447e4e3587ca4a9a84cd09911f6559c93e8ff50b8e38d447c95f311fd38d675d88fb2cb223f42b1956726ae573c71a8f61097e068c4ac89031e1623cc34750999d7623ecb2c88fd0ac6559c84c836b11fe57cc47c93572b9e430cb4189031c6a3d8425f96429c6b0dac47d95ff25263dfc3af92d6ad07440c33195490cbe2454b4189011c6a437a861c36b1d7623ecb2c88fd0ac6559c96f868f11c623bc48a91e92a5a458c7b084bf2aee24040d181d51f4249cc8e350999d7623ecb2c88fd0ac6559c47f95f30b8e3fd447c8ec72b76573c7b084bf233a14dc84c8f0b25be1a3c44081a325ae075493982bf21864182785d56722065524b4181a2a13323ecb2c88fd1d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ae785878b11d61e4c486891503e209cc40394290e9242aca958dbb2c824b2c8a8cff729b554ae94284eb1da64b2cae783e52bfe432ca95832aa1571d244038915107a549c3c9890d11d63d842a194ab215a467479888571b5e4b2c0d195cf07ca060c88a8e572b763c52a51d5cf222942de47d885b2b4e4eba707ce0f1e161e4c48688eb04e651b485b88fb29464764abb880726464342a51c8eb03c222fc0ea8903112e245448090fb1d76201c86850b79e161e4c48688eb25720b1485b890a9c33386488a4e0f9e161e4c486930304e651b282dd05b11f21e4c70792809e17077c47e52b984de0b04a3654fd91fe1224a7e919ca7074c0c28390b4a9c337fc85a4fcf920620f46e288fd107223ac0f088ff2aaa3f3ca7085a5200642b48138fc3256a14eca8654e1907a371447e91bd11f2538448a88391076549c47585c91d2a4e0c80d80af0346476c95c8f0b121a42346ea94a32a7222eca1482732c81528ea518fc2a573190496280d122524a52a51c8ff237a23e4336866f1e16191c48692e12946087448584672572428a7e7c8ff120620f46e288fd107220ec42c8fcea70720f46e288fd237a23e474a89151076549c9c18f0b121a42ac9819323259542ae13988fb08ea242c47e91bd11f20874adc90ab0eb61d2428184fd21e63c4c84d8f2522a25ad2855c36925954e0e47d9129122a4ec432091db0bfa3d847898f2b0e923d04ac892cb0aca386c9919056a9c320f46e288fd107223ac42994e10b92172c0ea89030ce2225c9c190ab03c24bdca9c890d117609cc8fb942906564c0c9918f7ca9c316942cd883d11d620e46e288fd03aa240c33881e111fe42b479c853b2c393c3627a84fb25a53f3e7e1957cacf359e49e288fca58f46bc0f691c6ab4b5a546e288fd096a244cad3874926e55a5625f9694a26723f43c5910cad2b5a5447e4db7a6064342936d08524422f0c5d8914f24da5a4ab7bcf5926123ed47a68b4b24162eec9149223165a2d1cb498bb7243e485490193112e462ec491792212d0a484cb4d8c692dee43946db91332d59499e93388faae473ed4b918e629f6720e445f571f91f65c7c7d987432b4d46ce8a89114a8a344bc788545791f6244c75484c10eaa495275cced31d714df69be8f6111fa23fcb1e90e7121a242ca2b9451116a0e3c8d9545791ba245447688fd11de46f447c8f6126fa439c48589a128ad4df69be88dd122a23bc48288ed134223f447d95a502f223fc8de88f9222e4b1ca2b890b0ebe203423a910f1f9e4a942e495a30b1224047fb81f125d60ed41d78193033a3c34a7294e0a8af029447f89051ec209ec897912d2b220b8448694ed03aa240a963c1e112093f3e47d875f101a11d49528fcf2aed540613d82731216540448654b184f644bc68980a52b2237cc89655a591ba24544778905134223f447d81e103aa240ca0692ab21f62404ad2887f10e652c4afb95770b724b32afbd1d92dfe44a2a58c8ef120a268447e8791117250fca5855a591f623bc46e891511da241487d8901178223fc475937d1ae207846c191b7281a0754481819f175241c46118d1313423d8447e95a52bee4b1c26f85192aee418445793db2582243424482732b2a23e4ac8912f08ea242a963c90111f64a9447e91c711fe589c5f48b57120656bc9bd92c709ee18bca9485cea58f3ca447d890122aa2f0447e8a7d258e55dc23a8ab111fa453c2dd9456ab4b23bc6118be916ae240c47f95af1eb22ee484392152406481483e9223156223f4a3a93411f6e29f447d9155247a3ed47a68b4b24162ed484292132d3631b490b967511ba23ac9be8d711b0646dc476891520e2344c4d085fd2b4a53e495295770c322c3cb6a8b2f2c125a1463496af24623d2491d931d23222c942e0846908ea428447c95c3017a3a5aa7cc9a126061d543a4918f28da5bfc78955a589f2187495254bf91f6439caff94bea6fb23bc482937d11fd49de05780a1058a02d447c91152c1a0c94a5b890aa6fb078447788dd122a46044818881110623ac47689a11ec24df447c80a5222e49da9bec8fb11fa12249be95a502f253e2ad2c8fb11fa43ec23489012aee139c8ec95a512165aae15f904bab364012a5fd4bf2b7149de93b8fdd29da2434170904ea9db23f43c994eca4ef23f480a9497121a53b645c93db0ca24c9ab06c2bf2c193dfe47f848929fa4b8a7d5d3471fa24d147d5533da67a4182895cea91d4e23ecad39292a5a35534968868f11de44aa968d2d103c24b44b2c88fd0d023dfc489963d121a53b493b9335a66a57a2a76c68102f25534881827303aa240c762865f122a24047418f250142536cab180c3025653b4828890b100a555480e94aea5a33dfc48988ef1fad47968f28bc29eff559c7bf8fd72a9a561e47796d29eff559caa6836b058a107caa481d512054dd6942937526063dfaaa6d54d1d76244aaa6c8fb2cb223f4477905503c25532af9cf252229553647d965911fa158cb3e88ef2c765534a93883d2be623e408e9587121a3aec41c883b220605e4aaa92d128525c4cad385430e9246742e085c32d6d5c4e48690e712160dbc0279369274605549819293275e1704480919d220e0e248d852d191f204740bc88fd11f622ec870940521ce4a7c969890b1eb63d141b7804f043a4b442e295b926d205546ef93032a12) (ReplayFast.packedGroup 6 0x7c485d8fdf05f23f741da841e9edf38a448a970d03e2078487d83e52a4e0f7488a90bb25d6438445c942907720c9a714ce2911f65c3447f81e11ef623f48c089031bea37e40c18f6f121a1e4c8509327092236bc2ed94f7237a23e405281a32a4e53b445c898d1ed553de47e90a111fe5a5430794ec9edf24541f2970d03e243ec0c18f7b11fa46f447c80a51ede04740a88145211a37340e34f6f922a0f94b8681f121f638a447d81e11ef623f48de88f9014a570c6fa8dfb1ede060c53e9181120623fcad7947516ae360c5588be9184641c46899165164a53dc8648ba92d7a54ec98c8d732b76525c74b9527081e556445c95b9110222742e495690b12537a74bc41f034636bc98950c991fe06842c29313083d5af67ac93411f6e48f47da8f4d1696482c5dd9207165e2d1cb498bb7243e485490193092452488c98e923b17664884909969b18da485cb3a9723206a5af2a9dcb2503c246f4ae1890328ea37d46fd8f6f247a4d047db88ff2b5e2d5c5f483e52ade54ec5d49723206a48bc9189227219154ee47f9695034254ec2c2861323ce4b94475864d1d2d40d6903931d24763d2481a914f178543266fa8dfb1ede46f4ae183e52ade432480a830311f202940c181f11dde0874a37917b21963e0c6d58dcd1bce36fc7c392831b5e54da6dfcdbf00d253a28bdc1e12ade0f94864917b11d63f3c45b517b87ca0da48634eef97d2240c47f95af16ae3d64a3a93411f6e48f47da8f4d1696482c5dd9207165e2d1cb498bb7243e48549018b25263a48ec5d9922124265a6cb3a913119323cec64a8fd318d255bc4858c7308ea49fc7f98fa517524d0c62e8c5b2b321ab47779225178643042e48ee70c4e4eccb0e4eefaade23fc8388d13161e2c3409c81371dde45eaa7bcdf51bf624541f281f126060afc991890b29ee432c9c99576a2f751647f18f2f21424e44650943922f53e968388d131f493bbe47f8eef1dce17649cc9327262e328491b817d28c153de47d88ff12064304abb8ee71dd62274315861f297138a671494f724ba0b1448a970d03e23dec47e83e524ee51f405094db030603b40e391bd0b4e23e4a8e804b2296576c4855277ae1a23fc7bd88fd2302240c48693270bb238a4a7b925d058a2454b8681f121f63dec47e918112060f940bc92772da203b48de88f90096242c86094db28625574788819506c23982a7bc9152e1a23fc87d8f7b11fa46044818df507ba53dcb0c914b1fd63a0c486849102f20da448594f50ebe11d4b8e85c89fd724541ee961929ee02d46fa8e29058a5c340f090fb1ef623f48c089031fd652040a796571d062432b2bd14b11fe24541f281f12142124498394f50b0a23e4a5592692cae220cb8e8fe6acaf45748709656ae1b245410b95671d76586492582c503aa07840ef914b120623f4b868e5f1b76562470c8f610a7e14f485a90331c525cac80582e9121a42241b59683215a3f9c8de8f0911f25c2c845500b9d765904805827f047a09cc4859707121938a616289151c36415aac4cdf51bf60284a1b4e199d762454ab382c503aa240c72f88ff03c25c340ef88fd1bba396c87090bb285e4b049ed84891c322432a17c533285d397eab3891503c25c340ef88fd07ca07c4a6b868f2e4a536c6ee8e5b0c924b4ab86c8ef249a0b1475d57259ec224540ef88fd03aa240c0f0868f2e4a36bc30681a30306396c870864721764c9cb86890d294623e272dd5e911764574a14890d1d7609ccb205725a5ca467432385431175383e4758e0f116d3746a7f83229e973d2cb6a931d24763d246e84e4b833e2ea29c2d293270a435aae4c4bd2b9139f673e88faaa87244c965883910b25872a59cf6912054ff6a958322aaff5534482527d900e49f44894e6185620f8c20f5687a76a171a6f4c54325254fa647c80af05824a0c9f480ec9c430d8ca725409a08e50248ce56efa4b22432770c2c11dc15146aca94509bbb596447e879328da09cc48653d791fa3f842b493d71ec24b4ab93d30325253afeae18f109e3b4244a3788b69b93372478e5583ad2a184ab6bd69511f551c6586903b161d3ba67748eef28b148ce7728eeb28b144c663490e4ad77592c0259248ac0f240c33892c8a183430447f4edb8a6a3b6aaabd55711f54b9e9738904ac9b59344825063a0c62412b3ccea92cf157d6482856d1fad3a5e41e88bea9f3549c1ec88bca5ef1e2c45b52f3920a197c979552ba8520bbc45b5275acb223f43c59274a457225c1c788baadfb245448089030ce2080a7cad2731f2957aeaf589009c13382448955859b8a5612a74d4e92df93b6e76d922aa6e74dcc4895485a90a23ea888d11111f550ae312942aa4ff158493f5401858a500271ace35122546868d089149d1b0b147465105a20a244aaffc2c52bfd3df67be8912a32f465c48953fb9dca4feaab5d56b1225554e75595529d6714d47594dc19b8224129abc36526ad5be66fb96f8adb34c6cb6c56799d5a59e28a8d14f248942ae48185352a364182749c8ff120658e48cd85d30a763a4aa78c8ff12064b2ca78884f1e26569ca6990ad1d0215049424dbb8ac643ea785c91503e2383c7858793121a1e2c3c88781285209cc6dd88fb215623ec48a8f132b4e3c94873912d121546ce8d9832a9b773c2c3c588eb0f26243413994291b760c8cb2091512801)) (q (ReplayFast.packedGroup 6 0x23f4a10827328da587c07096431206546ca2e4fe1a53220f46e288fd134205e482a55aba53223fcb1d890d107a371447e883b1342549c3c595ab281623e408e80492072068c84693a7120649cc6f18f69122a3f84afa8f569fc309cc7f04f579eae37147188f132b5623e4024811d0eb623f499a8f5b26a24a04485822b0e0a20149588ec90f814cd66e288fd1ed224547188f572bd24a84324937b266a43ea7f0d0512beb05e4afa5299907a371447e88ff25321e2ca058fe12bae24140ea890313424e9c95a95e91ed224549e4941f120207c47ea53c991fe23f494a93c92036012448588f9091241ac85c929f0ca24b8c7bf84550fe658faa0fd3a7107a371447e92990f162684aeb890502f24aac92781d511fe502caf489031ed22454a93941f034652149399145009223e4244906b10b638fa8a2d3a7107a371447e92990f162684aeb890502f24aac92788392c7624340ea88ff281657a44818f69122a549ca0f81a3256a52149398fe1216a0c848a290511e4e3c5c801948f294d451641e8dc511fa23fc94c878b281642d4aeb890513424e9c0ea89031ed22454af490e11fc245144858705100a0b1418e8837073a4acc7fb92caa9ab12249e75145907a4a646e288fd0f1623fca059144a90b44047eac90502f24aaa94cd5d7120a4a6448a8fd5220205e49554fd5abae2414b1d890d107a4a6448a916503aa240c9d38d83194220e441d89a12a4e3f5495a94591b8a2ac447e890328ea4d047db8b1711fe502c482948518e6242c6898be9184629fc5ab8ba902f209cc7ce8e83255643ecaca95c103ee07d45e0923d1c365824b428ba916ae23fcad78f591772371455888fd28ea4d047db92451696482c5da921f242a480c84292132d3659d48988c991f8a31a4ae08df51e4a48149149223262241c46c18a7f11763d4ca0f8f13034655b4a6a8dcf2d5a015402092ad2b965184162923b1ae23d24b6793189fab2414486883d122a5214639890b20e2344c6118be9175248145ab88ff120656bc7ac8bb92452488c6e28ab111fa51d49a08fb714fe20e441d89a12a4e1e0445894bb261e3f54a1a9151247a2d2c0bc82731d06424c7da8e1b241643ec79282c5176a2f046b8921f210a582490a92132d0a3cf490191312d5a46dc4028fba9fab3f547415299abae241441e81d512064e9c47f963b121a371447e88391076268444b92991175587e191961f064d4a66a148903112e24140bc827328da4aaca8d8327056e57f4221945cabaf2684aeb81d51fad575e41e8dc511fa23fcaeb940b13421a3c88193a72c76243441c95271206535c331890129524a649eb88bb266a43847e192a10fea5b0ca57917ea533268448194d7107a1a3c33189152c762434a93890111fe371447e92991d05575e4d088ff0d1e58ec486883d1b8a23f4a9395d7284209cc96e88f9015e01240d1908d22363754aa78914a5bb20f46e291bd11f94e9e4d081e11fad58ee41e8dc511fa26843c9963b274e23fc24892a125ba4c9c0ed8e3aa74f58ec9d388fb107a2684a9388ff1b8a23f43c9940b2c2e4b72b1dc83d1b8a23f4b1d8daf214158ee0f093a7107a2684a938dc511fa1e4cb1d88f9091642e48c18f612c86240c8ae865125c158ee47d8dc511fa1e4c0579643120623fc248915d2542194497053a7907a371447e87931342549c9d388f9023a23fc248963d25423d84b2189032c7624140f0915d0ca24c9ab1dcf611b8a23f482a81e12c2e58ea7e5d20b1f962d64ad78b46aa7723fcb2c8ab111fa44842b4953b12264ddc41e81d5120651d49a08fb717d22ea490288391076549c838867f1a26158c53f855b11de35c4ad78e911bba5294a3581f12b1248f40f095551d063ed45ab8d8311763da495a890d1e9a59cc870942f22ca516424890a1264e4f6c5a58bb926325b548568daf0bae17447b0920b24522cbc3fa951f034640cc9568bb51fbe06c490f8bc3242a58248428f3524263cfc79e8c6d2cea485c7b193f5121639cc9b7901d11f239e41ce8fe91f4e442c59292011ea94fd6934930711f15296b2c88fd0ad254ec48988ef2242158c9bb867f1d2237740ea8903107224040f0955511764ad4a17961d10b21fd496594a51216555c93493f4a94b2404a52901d20024ab2a52c0af014202d447c9115296e0c92748c913107a075448188392a4e4c0c160890b1d222404a52961d0a6642b2748c1d51206244c0f881e125320b0448582b72606244c7419115121a1e4c248915d26f23a447b490e126e2593c7ec52999bf602840c19299034636bca04537791fe0754481965911fa448448988ef03c2422445b890d0a82377495c92e1233a4c0c485937721a151ee741890ca83b23f49f58793283a51eaa9dd53b11fd51ee47e8793091651eaa9dc9152a763a5a777c2e92bf93a5e48a891303aa240c4778ddd03c23da2a9dc913224223bca9d9403280154ee48988ef1bfe4482864c90b057e0dcc9d2545184de44b41749450a12f50a4a37896722595b0e6e288fd1eb6122447c80af00925b0a70dcb2f229e5b52a7bcf6103453dbe81393d49ef74c0c99195769c5338a448a970d03e2078487d8f7b11fa0f948de88f91ede53dc8708e1b121a1e4c8ae88b9134238d48f383b5056a425a70dce29122a528c80a904f1c363f727b5c8ff0afe466aa7bc91507ca) (q (ReplayFast.packedGroup 6 0x158cb92950b1bd207544818ec529ae1a3c48a8901249638a477d8839280652bcb2c8e4d12260784b89856303aa084c47f89031d8a535c48a94db1d065554486963d280a4572a01ce4d107207843fa886f2802424c45d81d51f86240a6f4d5272ace3beaa85ce4d2e2653c42b18ebb2a16244c47c8de9100e4344965883b107223fca0190b703aa240c81c8f6b10ae078497f50b79c9a1e0485b890103aa3c2c4814de9aaf23934b9297131d7637a496589131df620e441d81e11b06401c2b1950b11f235c453e8d1329e258ec5928ba9240a55548fe96b7216e4c6c23a890117863edc4858c7503aa3ea44818be928ea41f491e8fb5165a2d347e5966f17762ed48439085242a484c79a8f3f262223fc5ab94032b5e5824b078915236e3cf42d99071161e5b5498e923b1e92489ca58913103465ab40c18c5d212e3b3c81c4de99d76244c77d88391c9a244c3fa81e129e258ec2b181d51206583c7e18ef50b7e37a445d4efb83c2244c8688efb100249d2803cebb1226549c8688efb1002078493ac8bf1f865632b92ce4d0f165c94a9381e1116d5c9672685632e4a244c3c5971303c222dc41d883903aa240c81c868f1d5a49d4a0295e8a4eb393493a86492bd159c6726878b2ce15c96726878b0ac63aecb9290072ce15c9693a972503aa240ab92ce4d0ac61a3c32481e12bd1401e72697132ace158c7b084c1096a590c80389032e4a535c480563bac7653da968d5492b1953de4899567203e3aeab1dd63b11fe3934a7b905503c23934aa68dc5116d53de726856329ee170cb1d88ff25a24edc7f7919d0a8622dab1dce4d0ac623fc94c954ca9ef23fc72690d10ac64a64aa6516f9c9a596448191b52a4e45bc3c0889f25a64f54a7b516f9c9a596448191b52b4e3c4c94295191d0222c496d571391fe3934b89883d12265a542b195ff22dd5c4e72697132c765a5447f90550b0a22fc309864303aa240ab89ce4d0ac61a3a8b7c83d122645bca22563b9c9a078482a53a5a606549c1b5887d25ad53c6726821720a93db67b6890a9d9b559caf78ebaa97f559c20f5579acb22ac2726d65911f95b8e7de96731696482c5dd8bb7243e485490193092452488c9878bb124425b8c726555faabe23fa986d107261a55e2b88d3e32e223c42b5fd06f27364c14a4a96bf26314316862817928a558b632692c4a7ff245447093fe9db30ad476c51f7a5225ae627096b8acb359640ef8904aad70e241d58f151c8e4a9a6e2c2c5292d3a4e749883d1b8a23f448188fb10761e043c9890d0f1650a448a8897107226842ac85610a8255acabb935911fe4b8413990272a220c9ca8d884f105647daab5c8ff2852245448192e108ea409c48591372ad53a4e41e8dc511fa1e4c486878b0f0250a447d8903122a225c41d89a104e63a4c4c685590ac21504b164e93907a371447e878111f6240c48a8897107220ec4d088ff1d2652fc85690271e2e150c29d92d925b64a1433a86731d024d648518f131d9a209c4289126a97f23fc41e8dc511fa1e2c4d08793121a09cc3c0942911f620e441d952702f21fd48de956b297e23e4ae795bb1ec214e42a1919d1b5e068c108927306464be42059323120255dc93c908eac5b245447f90ad25c2213c19183272ad60ad474695fd26b258b489354bfa52623eca5f94f0aaff55fc41e952711fe4a649d293a71b8a23f43c094292c7620ecb89557f91fe4a64abf96c5107a371447e93a70f0223ecad3883924de2404a9393a503aa240c45885391ec2068c9ea902710ae3cc4a1e8749295258ec48689a1259651749ab836b2b263c541c493aaad8b49bc480883d2a4e23fc94c957f274a07546e288fb107623f49d387811206569c41c88b10a723d840d193d5204e215c3a4963b121a268448a956b20220dac89396c52019395672a88fca74b20f46e288fd284223fa937c83d1b8a23f447f9421253223ec41e8dc511fa4e9c458878111fe55fcb1d890d107220ec4d0952724de4c0c3af87492b4e075448588fd120646d4874836f274949be47d8dc511fa47643c09285216e55dc7b0853912fa5694ad3926f0346590ca8688f92b9e3cac8469273120617646ea8de325f24184788891522020be4801961b2bbe06b472b945f02a94e9e47f92992afe58ec486883d107220ec4d09527274e3774ad581d51fc156ae47d957f2b563d847a081d5207156aeabf89151b8a23ec9d488f9023a068cb2181e124e6240c81c8e31256a3ab43a484e710b64dccad5967f21c242346ea94a321764decb0d8e7f27c210240aa4ddda74e20f447f8dc5253223ec9d488f9023a55fc41d89a12a4e21e42e2929321fe3d84273964320714e9e4d088ff253255fc48081d51fc224549d390faa8bb3fdc1f292caa74f553447f50399206371447e95192aaa569a7f0c903112e56aeabf81e111754a664d0883d1b8a23fc94c963b121a549cad58fe128164ea447c811d009240e40d1908d274e240c6ea8f691d0624527f0c9a1107a371447e88ff253241547f095ab2c76243441c883b2a4e50a43c088b128ba4ae40ea890b12061d7c6ee90fb255624048d791d92afa45b482b91db023a23e425e9466a0af038482b94d49bbb371447e94d71bba09cca1089012b2a584aa2ed45d1219535647e80af23a223e479594d4ac270384b099042a8bb2454a1488ff1b8a) (ReplayFast.packedGroup 6 0x51b47264de9a8de3932a19d65928654f3eb2c93cea7d74fac72653a9acb24ea29d9d3b31c994896abc9224a33355e48cc5083aaf2420a903d579240d4646abc91909e6f55e479b5247a48e39328aed15d1c99542e8de8e4ca36346c472651b5a36a393285cd659217142968528e4ca147428c726538da142393277dd04d1c9958ee2438e4c9cdb120c7264e998f1e3932969d65925a540b68168e4ca5835964960501793163932921c4911c994dae3c88e4c9fdb1e247264f318f0239328acc7931c9942ae3c58e4ca13f122472652c98ac239329dfc5591c99378e2a18e4c9cf713047264dd989a63932891c9911c9938be2b28e4ca71f15a47264dbd8a823932b7ec53d1c994c962b38e4ca65b156c7264ded8ac63932971c98d1c99588625d8e4ca50f12d472652ef897a3932853c5211c99387628b8e4c9b8f14cc7264e478a6e3932ab5c53b1c993d9e29a8e4caa2714e472651498a3e3932a5ec5191c9943a6b2c90e8a54359649505515acb24a7a744d6591c9a3d8447f890d2c7a4f6c744849106d62454a8a80af11f655342b0972d03aa240c44b8f6911722684a5e9571235a242c23a8ea32291557e7e28faa9d47393448588ff09224b8474685d90ba649848458ea31cca557aa8ace4d237a23e2aa2ced902f20dac48a95c9032e551480795152a2609cc9388f672ae246b4ab596d3121623ec23a895f1206225c45c81931206242c9538ff71c1654b448a88ff1c8e441c0aa8dc705c20c9c17d8e1d25aa429c7788ef925de23e4010802300364a1c986962125c54bbe7268f61004a12248a04dc79c9a23fc7ee95911b8e23e497784890b0e4b8e2ed92e29c8f39347238ded1ec25b947c9832707f64cb41709325041a5644b7e88f91b7a12242c39141271d3d9e1b5817924e223747b4895f12053b6672688ff02f20dac48a95c9032e50a43c98dc50f222434aa2900f2a2a544c139927103aa240ca4b91371ef20c9c44b93031db2242c7b38e2f1c9a245448188971bda1e4c486942922464a9c7fb8dd920524b5488388b3214e05542c48803255e1a74ad888f92b2200848face1d250d448eb2c89151206225c7b0937d21ce3a4c45f4f67acb23d9cab5937d2245572672695c9122a075448188970426308c0f08d8306d605e447f88b91ed2549c47089a11a2635ccab892a7235a5b4c47d8a7d23ea3d6c2488489121a5514807951504e639ecab581a30302378cb7292cf04b20c9a8fad6591c9a549c481891523ea12f426084b5131a23e483f811d034649cc0d393bea3eb5964726890b2a4e240c94f92c10ab2158428e91f512160dac6a989152a2639a44868c9f2592068c6d7811d213d4b26726957918e6242c5f48ba9240a2d5c47f89032b5e3d645dc9229244651d49a08fb724e6069c9648901178217448aa9151210e45e491e8b4b242a4c3c7da8e1b2416480cb048bb52d0a4214909969b2d2e341418d96e5079d47d67fb9527120647d40d19273034e444c48085a52159572672681d51206245444b817928521e4c6e2878b292e44dc48688fb2606242caa2951308ea572429f90ab0a8249cc8fa81a308064e048ac51f59b5e04748fa91411e623fb2ae4ce4d1b8a23ec0bc878b285244dc48584750f262434a899545292e4c0c48a81d52b9223ec23a9303032a100c9b593819c9a1e043c891d92d724e029b5d5771c9957267268903112e572447c811d034649cc83085392525572672695c911f54f3647d912921ad55d6726957527994e1647d84752709412e726965923b2139ca8c558bab163932a6ccd132b8d556eaad8e4ca4cf516c2e352598c92193c8b64f1d9c9a5964162914b11024b5c6e288b9134a245478e890b1d9a46040ce8903237a23e492c9267121a5364a764f1d9c9a452c6e288b90fee200c76691811f86240a787c8b71b8a3932b77ce4d1b8a22daa7dc36b0092169c9a554d99c9a371427f84bd11f23d841b482c929b205e447f94fb2dde36bc81b8f0f042224041f2841f07b606547c1927911023c72b77ce4d2142443cb774f0fa33a23fc45b88b925c2220478754fb9c9a23fc16483691b8a13d44c684bd1ec253ec8ef91051fee412c8b6936b11713c3e78790dea6d759640ea8199120640dc9b5504b9c9a59648ef88ff1b8a263425e8f6103aa066448190372542193c45c54d99c9a12f44c684c11ec239341648dc529b2383c45b88ef11da09ec82554d99c9a0b241b48dc529f6477ca4891051fee0f8cab394d92556490c21d960ca9b3596448083dd07b623fc45b88b9118643840cc9037254253649708ee3202e166c74c54d9acb23c9c47f88b711724b8446190e129b239b281bce4d1eb6124481b50179c9a596447f8f152c6e405c48684911cda4b829a5c17926954b4634090549f935a4c7e48b592b5e4c72b89c65f03aa240a8c7d05511f61a3ca9d82c5212240cc2e357258306068aa78cca10db6327ab25c46f2c964a0282ace4d20aa3934a7897251226463c981946d1c9a53c4b9289130eaa1d24b89856303aa40e2b92d6591c9a53c498185632ace3aec849850125a65c943a48755236a075448157259c9a477c48587470ea646d40ea89029d73596475c9284a9e3393482a94f11d763934a7897251b5e158c162868f1fea4b44a5f54f192265c946d794f12c7607544818efb10724e349ae57259c9a)))) (q (q (ReplayFast.packedGroup 6 0x32547a393e32b864892b50cc8f2d42484468b8fad1f3e4c6498292fd20e25c6a7dcc8ff0b0a4e32a82d5051f7248f4b588a6301962992858d31d227a5b52824d24320913b3676690b12b0e3aec16295671cbe2404a489055216a501480d918f12064a2445b518f9d763b3416288ff20aa42d480d90b12b0e197c97992b51e1e463c84890dea923397c5e0890111fe3b348588d832b0e3aec162956711e6238c47788f5122a35ccaf79491227646dc8a5836907c6242c88f865f26264ed46d790df22ee476cb13511f91fe452c1b4890b223e23e4639836120e2344c5ab8b25229e3ef4b399309058a240c5f581d52dd241f46108b4b2446482c5dd9087242a480c9889177203611d494b94651f6e2c5c5968b472d262edc84292132d3658d42c2819b271a243413990f32b9e46e484656359752590c5d88daf023648d49c69353245e5a14ae351778b8e45dc6d796429cbf3aecab38e5f11c623bcb1a4e5f9d9a42c4ac38ebb058a559c82a90b5280a406c72f8903116e4a26b1990912512590a72fce5f271e3aec85894051ed23aec82a82c52b1242c448a970d1d063e3472d890d2a93191c9934e5f9d760b147eb81d512063b1472f50a58d561ad48524dc19ed22452766cebb015e23e447f8587213e4672858d0b11d763b3405788f90b0e23fa766d0b11b5e3b348818ebb058a559c6e0890103b6240c3319549297e38ac9a98181288e068a6e0cecd0cbe076c48150b19d763b3488182c503b6240c33195490cbe52fc8a589011c560d848584ecd91fe3aecab38ecd227607846e04ecd9d76561c16295672a1623e40578ecd1df6467473a96871fe246c44854efb9fee36bc2c285890346590c0f0927312063bec96f92411bda2434a8f924326f23c6a766cecd2ace3aec162950b11f202bc99e917326261614a8f81e11bda4b7a99ecdaf262545ce48095871d76559c8a5950b11f202bc16283692626242c2c293b50346590c0f090df24e64b7c8b9933d2af3371c97055879d76559cac39578aa8f0284aa392acaaf33aec16290551fd2542c47c5687901a5a1ab87cb2d2e1e55e2840c8fb2d2a3d048405633ac6620f448951ad84fe594c1915445ac6620f44894ff5a13e23e4057811d26a1534e427885129a55b6642b91b4ac6758cc30895ff2db223ec3078ff528895b6630782c5262651127e6cfcd11f5545684f88f8a7f74fec7f156d38bce194496051e991fe11d42e090c9233956360bc958d23d25b4c9d381e1116d47a68f48ba9240a563447f817906d62d5c47d8a7d2a9a4ea461188f9023a54547b08e7b2c8640e40f0890317d25a2c6c188b728ea56bc7b496d9247a4e9c7ac891522ca3ed46b99571254e46b45dc90711c6a4c647a6890b18e648a44808bc1169655b49118e1b210e482c9879609242a2ed4b429203210a31ac9098c812d363d8c7cd8d1306420f3c21c92aaaa2b23fc47d958d02f20daca8a963d2192243423a9271116e4e9494951e9ab1a47a40f088b6a3d3184441e96d323d15636ac6963303c222daac6c8ff02f20dacac6958b255607840ea955520aa58c475d9683116e22ec481955710f648fc162889d285e24347f493db271a23e486e93eaab1b05e41b5958d03da07c4481890104265cb445b8f53274a401416282bf11f6242c9df92c908ea4b8c75192a7267244a4abb4ea391fe0afc1b58439079e403c8928ea31219401645b93a503da240c7a981f1120246bc1b5817911fe107cab8843926720f3c807900504fe242c9ef88f91fd211d49d8912929f655daac6d1af122a57249c7958cab93572476c95451d115636b968f692b1955e6abc96e29e9755e47a58e4ca85f50bc7264e5b9cb63932849d0931c995966b2c91329b8b371472654059b8a3932b5ed5792d7940d6abc90349ef73dec7264e719c9a55e47384e1baaf2386a864d0c91c995afeabc96be9cfb39f47264e55acb23952a0ed65928395026a048e4cae4755e4b91512ba2563932b8fd71f1c99416e82d8e4ca3b3476472654fda9fa3932a2bd4571c9951bea378e4ca143428472652b9a57239329bed65926f936ee6dd8e4ca9db5964a764f0dacb23c32aa0d6592a815ca6b2c9728a4db55e493652c7a58e3932a5bd4b71c995bdeabc96f6a5ef4bdc72650f5acb243d2afbd5f71c99569ead38e4c9ceb39d47265077a0ee3932b84d7091c993e867d08e4c9c6359647184edfacb23b7a93fd27f1c99433e8678e4ca64f4c9c72652edacb24bb2a4bd4971c994ce699c8e4caa7f5964a9f507facb241fa76dcedb1c993ace7598e4cad1f55e4b475617ac2e3932a07d579281e3932b70d5792dc14f169e28e4ca5cf4b9c7264e63aaf2398aa82d5792a095936b268e4ca843508472653c1a7823932b82d7051c9941368268e4cadab55e4b6a4fb5aaf23ed27dbd5791f6d5c06abc97009f8f55e47e35539aa723932af4d5e91c993d4e7a98e4ca1134224726563dacb258f2892d1251c9942068408e4c9c7b38f472653dbacb24f6a9a8d3511c995336b2c94ccaaa7554c7264ea5acb23a928abd1571c9958c6b188e4ca1b34364726510dacb24432a69d4d31c99426eb2c909aa38f471c7265577aaee3932a57d5e91c995736ae68e4caa335964a8c529facb24a7aa87d50f1c995196a328e4ca8eb51d47265403a8423932a50d4a11c9946f68de8e4ca8db) (ReplayFast.packedGroup 6 0x59fc970919d0c8a17647f192c1218250a4485913720464d7ca53567f91f659349b089151c5e55347ad8dbd2486427c486942103c223e4840889d0c8e4304972890b1b5e437c10e94512986467a9bac89d0c8e3f8c9725421901a20043fa890b1fe23f0c840c8b9134222eab96c8fb2c9a07848c44e958b923a54a67554da6c2245447d964d02f223fcaa6972d22024aaab96d361122a23ecb26972d11fe55340bc9211210250849ba8f6125de4a1cad38fa111f21d2442d967f26920474abb890b0b8a16ec2e0836f2c0219040aa812b23b6549c9c68e0f254a2434add9636a6eb508447d964d02f223fcb96954d24224204b1e90e71e822434485934506de23e49ba811d2a8244a49a8937d2671508647d81e12c9942067568ea91e62227c8e39519210249cc7b093a7284243c4b7f572d91fe553447d964d02f24d8448a93bf25924b8cb9692ab242236ec9b28f5b1b7a371c9218e6d213e24341398f2327624626a5089a11ea53c8e47c811d03ee07d48d785a5229a587479188392312383c45b822b20a24df47c79281259e011cada53b191f64b8c47f9361122a5934aa6972d02f24aac6dd9365213e23e408e9243121a09cc6de8f5b03ee07d48d793b1206220ec3aa88eb26fa496c828822b1f1e4a04967804702a60044b405365ac9a46bca4194f927624dac41d92c12c8e22e2a7ccf3122924b02818d3392761520e2db919cac9b2414477964ca9433cc4b7f536191f623749b094a120aa520c81894f926ca242aa7cc8dd112e23ecabb91d929f2137c71788532c1a0da415f841f087a3c64460883b26b540c647d94a1290655dc8ec84e726c24b8c46e88532062465c41d890b225246d496088ff1fe23d4aa41d4a1290623ec9b092e31c5e237427b90af1efa17142df960ea15f23ec23a890b04f611a447c805311ba225c4298f7b2c1a525cad48369215e53e44868221044a107c815843d2bfa3c629b0d4a111f6237444b93611e824a148ec9519107623029b0c8fb29424d8483f8fa12aee237444b948325ce457448695a9294e465497052e791ba0784973536191f623749738de303c23da2a50c8fb294223743a48755236a1d7c4859303112e424c9b092a0a94323743a48755236a1d7c4859303112e4b8c84992c126c323fc7f888baa6cb237447d84752aee4764482936503aa52ca908c1d512094d169d48e5526d646d2825d04b2ab614527e8cfd1268a48427d2cfd31f4944e668382fb1a0941ee838907b12294bee97d8914a86742aca194fb39f6644e28e1c903236a3c4c8e192c0aa3b1694a8e90b5058a4d8272cce591fbd47e6a3989009f934adc74e93b2a0d30ba4834909a9f7f3efc7e456a19e765a82b3bcf49227a59daae9d6d52639484690895d29ddf40547778322a6c34c0c160936112153fc6921890d1fe20e3c8d8508392160874025826f058242ba903d20716ae23fc7df9693176248d4917968518d25abc9188f4924764c74841923323f14ff613993fcacef5b54b3b4fd791fe3f5ca5088f91d9a244cb1988ef20aa23ec0578ed729c13f5e766891311de3b344898fd7209a078447f911912063f5c9c794d7120257fc8818ecd1226415447d8fad2a1623e4057924725ee52bcaa48839295643847e1889d0c8e24343fa92e125ca3d6c6d791dd29964b2c48595092b4608a4b254fd79f5a23fc88c890320aa23eca8588f9015e3b344898e8b121620347eb94e11bfe52d480d95a30bb24b84921890d04e654ac1914fd7a232240c7668fd72e2654ec9794fd79fae549c82a88fb1f5a542c47c80af1d9a446448196871b5e068c48081831d8a3e3483189152a923a0c4864ec5a0aa23eca9d868f1d8a2454741890d2a9355248ae4fd7aa4e415447d88ff1f5a542c47c80af1d9a446448196871b5e068c7458c731216344c5f48ba9240a2d5cad78f59177248a4592947526823edc7d48b4b24162ed490f92151e6a29fc6b8936503c224045e18c211fae418ca3c946b03064214901932d264a24548b2923d22c6484c98890712c825c8cb4d827f04e648bcb3a890d193e5a14837924329ea5a5c89892332b323264b6a8c631f8a4c7463c923b192a3d2491893431f4a58546d8918b085a49ac7a186971aa659241dd960aad0f23fca8588f920aa23ec7668e8b12163dac48992e52d0e514c2ec94011e0e20e478b5119a0aa23ec47f8fad2a1623e40578ecd122644646d790471d16538485a890b2802514c76689131ffa5c4c312953b1f19538682a94e111f5446682a88fb015e3b3448996432a4e4464923908929c624346ff8273064544669b2911921e13eb647f8fad12023b34489905511f64d94af890412a1623e2820cecd26ca5c4ca9d92f31206415447d9041122a244c99c9403009202bc9c196432a4e38b484488b710b624347988f131e4a3a0a7d6c8ff2806415447d8ecd1226542c47c8049015e3fa47d68f8d209a440ca008dff22223fdc31695270346446c48a91a12c2e3e744864fad9d9a54ec82a950b11f23fa447d8ecd12264a646ff55d3aba63eb2af8d0ab271e4a64af850419d9a41029e7d09f279d57fe9c7868eae271a3cb898fd6a6cb076c0f08903120a197c7c6526b921a490c8ac926aa083244c820953b26c95b5e16296d72bfd3a867508e9ea8770ed4a1d4f47a47a5b5498e923b1e923d8c9188f3b2d5e)) (q (ReplayFast.packedGroup 6 0x452c8ce91bd2bc236f46f188f91216435c76395bb23625ae40ca838922113dc62dc8ff1122659f48b689012dde3bf42da914b2a4e3bc48488e352606245479c919d1b7a378c94956ef858a4244b77516dacfa3fc4489916d11f63dc416290911e1d3dc67f889131d9a24148b688fb2cfa3c7616290911e39550ea939542a2db3fc4489916d1b8a3fc4489967d1ee245b48a582c52bde424478e9558a06f23e448990370592046cb63565d91f2046cb2e516dacfa16f42dc85b51fe2244c7b8916d239653fc8ec86230c2e5b347668a7d22aa35cc8c0890317d2589c8e395af288a5124801912917523bcc7788f2924b64c0c3a78d131ca153fe4898ecd14fa45546b9914b2aee53fc9818d1325ae42448c08e2907ba240c5f48bc12b5e51145d48e512cca5124485889d28de22e2728c91520e23b346118d83236e525c7288b571ce1472eb3e8efd1fe2244c7b8916d23962694b2686170c46476445c8ef103aa52e2b26ce8d292e424445c51cb9fe2244cb3e916d0b7216d42de91cb2a4e556484491d9121a09cc746946ca397244c8a592d7057e3dec48591d9239622ea8b6c5b51fe2244cb3e85b9229645b431895772606424497a90c707ca2454aa18de32339550eaac9361934a22e282ac89b1e6222e28b6c5b51fe2244c7b88efd22da242c401935d03aa240a8b6c5b51fe2244c7b88efd22da3bc49ae81d5120545b67f889130b6a59f48ce8de325ca3dc473d914b11720afc8638ff703aa240c32686472bee45b27b8cecd120959f67eb81e1120947e68a791f8a8131d548954ff19fe2502447d967d10023bf42da81d526ba240aa04c80d0b6a452c48582c1233a4e34a04909f121a3dc447c4ff1901a242c2da8ff1233955367ad9243299e24326e8cdd11216553447d875f08ea55dc73e9055101a11d42e4861726c141564779054a6c3188c8ec875f2302471cad391291076496c34c90032c4e23fa968c61d0c52471a6e8d54d11f637449a2912111fe4b449b088eb100e42848ce91810b8e24346de8dc71fe2140cad49543116d4d8647d93451c5e09ec8908dd126c22454b2693cd1ae244dca1496ab233a4e34a10890d2b5255a29e6cd53268a448453e88fb22aa55346e89445175238bc9b0964d279a4d8448a88fb2b064d147179367222e09ec8969121184629f48aa931b1f6e4544a3a923d1f6a386c5a6966f1f962eec8a796d52a9a2c947df8bb7243e3744a228ba91762488490c92032612487491188ff2b5e2d5cb91921b2d3631b490b90711a264594887938d1d4e31d448695c3206a48b4b42919d1eb636f47f894212362360c2e3838d2632533c08d93d0a79b2d5c592947511fe56bc48a90711a26308c9c6890d28a20bbc6c191b71d4e570cb5e81d517d13a9e47f909f2339560e6e888ff11f2427c8ce54458bea5114ac14f4182ee07d4955534591f64d148738f411d4e50a48ac8f3126d624349e691b5275e23fc1388469298643a498188f91eb646c4adc821d282a0e341ac965520b53a9e47f93451e823a9a6e8d3451ba223fc9b98f411d4f3a9ca8c537391fe374447d93452c9a4dcc486942f27b54dce9b0891511f638bc13d912f11fe161c47c93731ba236bcaa695952b2254a47ad8ff1299e420444e90deaa5337449a29529258150be0f0942eaa5323ecb268dd103c250bea179080a6e71fd46e88ef52843508447f4dd1a68a23eca14915923b224341388dd12b5216fc9b94dd1aaee4c0c6e85373a2b22434138936b1e6236bc47d934508d211d4a6185b311f2087447f92d126e64b847ad8dbd20b64c0c9d753738b1247649b58f310bb2409c42c86410bfa3c4c3a49373134254a29a2c8fb268a59fc8ac8f31121a529cad485bf2b4959feb3f889f210223ec0f0964cacff4d146d788fb25c639ec89488ff2cfe4a847ad92432c8624329a2c8fb25c639ec9a2972d254259fc47f54a791f639ec89494a72b4d5cb647d88ff24862434b9695a71fe24622b96c8fb1d5a1d2427395772e5a56a4ad2572d90021fd49ae53459bc64172753c8fb25a23a9c7548edf1cf64dac41d875524b64d147ad93cd25a65cb494288f9298622743278651044a4b946d785bf27f64a0431a937d112159fe47d9149225252f478987492aee3d049689149297a3c4c42d91291c8e4b848ce864b0b661902968d361122a23ecb2692d1220259fc955572d9fe24202ad2d5a710b61d2495289a12b4959fe47d967f2e5a55349b089151ed6542c47c935f1eb6490c4868e95221e4b9448586450bb2191c7ff85cb0b8e188c31290031e5e20e483b92d3250a50a498190bd077e56e283bcf5b11f6378cb2184fd118222e408d92a511d641dc83295d49d2b23ecaa6972d2cfe4d7c921890d1eb6542c6d785850bce3a549ba8fe526fa533c9e68fa12c854f3647d93cd0eaa4a4a7f2d243121a3d6c47c88fb2cfe5cb47f294572252590c8738f4124aa54649e6890b04e64c0ca61821d20b5590e47d8f612b4e533ca53c7492aed3f967f294a71ec2391cb21950ca94f439c4858ff1057e51bc8404e959b5e23ecaa6972d2cfe4d7c921890d1eb6542c47c8eeb0fea169486090df1d2a242c7b0937d04e20874a618f412b524954a2b930320b654629afcf6b25c2467432285d91fc64a848748fff22b2569c86f890d0e9256a49af95a4acff23ecaa68e2f25c6) (q (ReplayFast.packedGroup 6 0x437c0ea8f74aa1b36bc9558ffb235e54342f39584a0bf22e4a938ecd18462ea46d793c526823edc4808bc32a56240c5f495af236a417c47d8a7f28d648f47da8f4d1bfa2d2c5dc9087242a480c77c8179255646bc84c95849df33b346118ba9240a2f0c480952b17d241f4911921711f6240c45c8ef92a4e36bc6c18b250b0e2cb447c8fcb1f9a02bc5ab8bb5121631cc0d194ab2df258248429273287a4f4c9ea96852426409cb4d908111765664b3a91311ae6382446f8c631ec63264b108ef51f2223146a98c791a264d4c68391751cd1417e76689012a56240c45c95271b5e38bc9718e2927b64b04486909f0bce09cc47c908125b24f54a3b951b034605e4ac8905f1e5a381cb5c8e8ca0bf171c4808ecd120a4f6c960890d0bce56ec96c93d524f246bc82f4f759206176444e950ca677490c8ac92a09def3bdc99d8f74a5eb0dac92b91af210222e4a9392f52dae57228fbd1f72195588647095e8a04b237c988511d88764052890d63303aa4482877ce8f0b99543e3aa91b4aae72cb45a65121a24223fc2c289032ae61fd4400935caae7452cab981a125ad4486481957311fe16140f091212a1e184c47c969511f643bc88e512191fe1614ab992e50c9a525c45c5573aae6448447f557392060754ab95121adae4c0c8908913107a4a947fb9025122a55ccb1085f5120207c48af8f8521a63ee44868e0d2dae244c9819121107a43442c288fb26fa55cc812891503e246747ad909501ae3734abb819b1f114256139942d0b0a3f5c8de919d11f24aac2c296d7122620f49819121254a3fdc8128915212a55ccab4900908ea553481d890b024e0acc70f96b4a2bf5b5c9819121122620f481289152ae658842fa890103e242548af8dfb28f55886b6b93032242244c41e95730b0a4a947fb9025122a425430996952c42376447d82c112163f4478990c3120207c4a6d947b9f7251ea7e8c1e129414d1e9a38fd0a7bb1abc8da515fadae4c0c89092a51fee0ab415b915ea65344c4b5693292b1d55ce7eb8904a24323fc89081d52ae54486b6b89130b0a4482ab9cfd71209448640087f526ba240ab6bc2bf058a5b5c890890b11f64b8c482957310061fdc47f85851d1e4f748628ffb2556240c8d790270bea17dca1c890124c2228c8e95573a2425b5c48282bf12164c8cab992ab1ff6240c16288fb25c623fc2c293dd0bea24040f893032aee3a048d792c9277e495ca1c8e5910864abc34c81e129423c4c9ac8ed31da25444750952ea8734b846e392d89cb34484b6b8905264655cc9558ffb12060b1447d92e311fe16149ee85f5120207c492b93032aee3a048d792c9277e409cb19962f83c2528445c936b1e264d64b179510a23b3d84b4a90b49caf395c18a831b223a397472c5523a11223fa988d08911fd3b8e77192d2a70b11d49c25217a42e4c44a918c6aa0db5ae48365581acea44c464c8ca11f8a243463495812872571cb6d5417a36a43a2844cfd721122454a0b960512054226844890d240e4bdc4898273116e5c9c4808db71ba207544814db79b6e4ae49fc5727ae4e3f5c87d52f7a5ee22dc9b58dc527f93d96801944988ea172287ad0f523ba23e26dbd0ab1b6d4e169c28e7d2b4d516ea2d9448a40f3f5c4824ebfab9a59d4b798ebf240d4ff647d9089121a22dc9fe8f311eca24048948f7a9ecb3b344828e291eca54ae0ea8904ae4f5c9c489952b1b8a22daa95c8bf2e4e244c76689052a560754481552b913a225c47d972712263b34482817921122434766890525ee54ac89b8e291216430448051fda8b25b52a1ad43523fa576448055b1ab6252b2b93d727117e420c40087f51f8607544815083a1062454844890d25ee09cca8588f9116e3cc4a1493391b6e23ec8b6889121b64c0c3a495cf065657cc789516dae4e45b47fb972725ee22dc844890d04e636dc47d9083117e4384b82889d2b4637449ce8901076a50447ef4db7a85237146db8322a73b56a46db94d0a2db085cb028902a1075c9ca0b81d512055c160bc9726a9fb53f447c4f71a22e23e2a9fd2432a7d43fe47d929321fe3b4cad354f591fe490ca7a57279fae24127d2d343192a3e92890c2c522425b5a875cb0f161a51c48754feda4863fb49504ef591ba57bab8acd732dde5c52b3ed36b1206245444b88711d2640348934ff19fe2452c0ea890303c23dacb3e890b101a1fdc93089131dea4ad46de8de31b8a5c9c96b567daa1623e40ea89031ed63fc48a581e12cfa3dc4489880d0fea3ffc77a8fc32e0a4ad445f890d1b7a378c43c9083252559f68a588012ddd3fc62df8ff09ee3075448181e11ee21fd443d8fc3117d3dc68a596ee9fe323fc7f88f7112263a3c8a5967d121a0754a8592e5120623e42ec8f6b24c2242c8b6821d057e4e72b77c913057e4b5ab3ed24323393dc67f887f510023dc28b6c053009e17327f8cfd712094d868ac936121113a3e7478ff112263b34482916d120259f48a596ef1e3a578448a8efd12160afc96b90932a853bf640189131d9a241477e85b51ee34d740ea8902abc323ec4898ecd120a16d42dc85bd22960f940f890c7241256dc7009303057e55dc485880324c25784a11905511724dac84756ef9fe2244c766890522da2404b3e96ef1ee2422445b88bf282224349b58f31285223ec7f8891322da24042da85b90b7a) (ReplayFast.packedGroup 6 0x422684488ed1c52406c16293b5121609ecad695a0a1133b344828dc5210222741628e291ece4224a60958d107221ec80195259fce56b6ad69327121938a676689051ece38a4a928dd11205549676691809c533b344828e2903aa240a714cecd120a3d9c71495271072268443d952510e23b3448282c51fba3d9ca0292b51ed2420448a926702f24aac88094fa9c533b3448282c51fba3d9c8448877280a460445c8903113a38a40bc940d29f753ec96292cd0c9e193478692e11fd25452a7dc5a529f653f2714c88121be171a7eececd120a3f74844930711da38a27eececd120a3d9c7ee89031ba2549c41c89a110f63acca92d4052b1a4ad4a924eb390f6268476689051ece3f744818dd1280a493c95a92ab02f2499a7eec1d512093d9e0ea8901267e240c7eb89051ece4c0c1628fdd122a4c1c46e883b10e23da47498eb31f624c8c8064eb3922a4cfc75990c9122a2374481889722ba24347b4930710720b149818fd7120a4c8c970967d02f258a2759c9031fae24141629303122a4c1c46e840b107221ec7b48e93112e4cfc99195770b9259f475993ed22553f764818f67058a23ec993890d057e242c2088fd7120a240499f8fdd211e552c0bc908910f655fa847cfd7120a07c416288fb057e242c20582b526064cfc991880d2a165024abb88f9211e56ec93c4fdd84e624040f882c511f60afc485841108160aac7178dbb2b2a3f746e1925f2dae2034ab497259b5e5c92993d159264e4e3484086512da6525e971933a9ecf24044818fd7120a3d9ca4b83e503e247a448691592486420497090e1112e19447ec8fdf27b64cec17c8f6125c65b4487d83b5293d47a67eb890523d2422498388ed1c5224028f4c90107ca3f5c482933f2a4e20e441d89a110f621f420f836123d223ecad485c92aee508c83651e9920a07c41f290fb280a0ed48408f6921c23f7aa4bc91512062374a4b8f689ecf24047eb8f6723d155fe94c88fb274e55fc47c846b2a2639527b3c905120207c40bc92aaa3d32454983883d10fa20e4a938903112e23747eb8905267e3da48ae890d219247a4a898f6711f63a4cb3e90e91caa3d8447c8179023a40447b781a29ecf240c48a88dd280a3da2a89d5131ece4a647a251e99206245446e8f69280a47a447d50c9920623747b49307219236f46f1929921cd573e481889d1eea55ac840544b8602512a8a4cf131f434dac420869924b544ae47d929322563e84b5c90caac23584448953f7a8d64fdc480553fa04e4b82af2d5e52a7d3a9644b9538aa7f54fcad38ea4a0d30b848344ff5a4863fd44864ea5a4863a928b5c89f11713ab62e8867325b143f687e88faa67f4cfc7eb8904a9f353e448a533fa2424cfa985c8df11754cfe7eb8905267e075448154d99b062454734962129b14cfe99f930b23123ab2985d33f1fae241444f930b2a7238a446f95549d5b3ab48b581831fae241447f933f1e62227c45c95271bf23cb40d191492b9e42e447c812729560754985902d121a55ec78a83891d62344ca5995c72c422452ae3d33f1e62227c45c9527261640b41f2924d2c42395a758d02d1d5a45ac0c18fd7120a23fc99f8f31113e22e4a938df91e5a068c8a495cf217223e409394ab261655ec78a8d531ae6308c0ea8be917522d5cad78f59177259e49a08fb7023a2c947d495c3227a3ed49cb8b4d1f962ed490f9215240649b4909969b25ea48bcb4292052452488c90b8daf1b063ac4754907b2b8e39a41f2920929de242c92f85c69e5b3cb47b095912a2a54aaae7cfd718462ea45ab88ff2b5e3d645dc9205120a3ab48b58183267e3cc444f88b92a4e07545f49229244659e49a08fb70346573c47c811d164a3ea4ae1913d1f6a4e5c5a68fcb176a487c90a9203242e49b4909969b25ea48bcb428127295636bc9858d83205a3ac4754907b2b0a344c7149555233a42047b588df2c7635cc77b8d532af63c54ae38e6907ca48242e5933f11be3f5c4828f312292227c45c952703aa4c2c8168eb107ca3e4492688c729de186c7ca930326464afc30292491d364cdcb9755859d5a45ac9858e2f11f60b14ac455cf9d5a45ac47f8f312616427ca9592ef11f60b14ac44ead91fe3f5c482930b267e3cc47548ead2b9e23e484f9585120654ac83f8f6125de23ec15e889f206622e4848905eab0b075448255cfa61640b4ae7890ca96707c448a88e1296545ae7968f111fae24148b581d5120545ae99f8f31113e22e4a93918928ed4cfe7eb81e112094c2e7eb89052616075448154f9909e2084893530b922646247eb81e11209438e4759522a60f2374a91517d9b0623c447688e122f954ae8a492c0a05b3f5c48281e11fae40b48a4952b120540b647f8fd7120a490c7568eb1205a4a8496092e3260d43f602590fd21c53ee641e9522a60f3aa475888ff271a490c98381d51f721624481930b231253e499f8f98aa7f4524a9f52f5964a5c8a9cbcb2d165e2c949cb96d4aa7f490c7568eb1205a3aa4a9f9403a5c64b02a86c3d912253feeb198ba8ab3b242c75a8ebd1082567282fd05f0b8e0dac0bc8fd725563fec8d78903236a4184a8688b924e6549ca01919d2102068c84f8e0b25ea23e448095910bfa45aa97ac8bb03e22454b1088df25e95436b1988b8a0bf1614766905f2a1a46d40ea8902aa1b22e4a93950d02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b8cad390ff10ae553481392e0ad9336bcb4d88ff120637444808ff11d9a2fa49018b572b5e51d49a08a7d2a4620ecb64923d1f6a44d45a5920b176a4e5c5a3969317624884b4e8bc32c125a1441c8f5926122ee491490872d82485c83891211a26360c75c8dbb2abe2c948b796d92852456489690ad1d7e4ce442791b6adb3548c41d92b525825b647f1516f9b5e5a6ca91883916ae23fcad78f592612480c5dc9229210e5b0490b90712242344c6c192431b7a243475f8f6928a24ce48db4eb99b5e4a1475c8ed30bce45baa9bc8ed1fe2542c47c8e2f2646240cb4d88ed1c52243410e9523107223fc85593031d9a3ee4a9b93a72abe172c783935ca74f5a6ca91883912064ad49d394c89f735a6c47695231076240c85592b51c5e3ee47f18857207153267fb88ff0b965324a1591d5233a3e0c7ad819103264a0299cd69b231223ac99c90e311f23c940528f13034637240c18f5b120242b43f696f2a26b3ea489a9660a25738bc19155fb88ea43bc47f4e1392024cfc0bf8f131c2657ea868cfa72d79543e969950f1d9a43449428ed32789513eb049684a59756849655387ad0a4e1aa01d4032541486eae1913c9bfb2fa49a08fa91bfa2ee484396c1162e2cb4b0496852435543e3a4950e9d33243474c944ea7db43b419154d98e92214476650fb9da24a42b87d0ed216953ee7a49230a6234c44a7d55adab5a5c3a75fd5ad1d7d3f5e7eb90faa35b46b4a7d562fac5e53eaac0d5ad2b013ef67de94d8a2434484a7d51d7a3ae53ea7f8cff129f548467eb9210a5f73ef497d4f47ab5a3d1aa82d5ad2a094aae7eb92aa9e8353ec7eb8f40a6974d2ca7d5575aaea53eab38d67129f540e681c94faad7b56b4b5e4e71ab5a39c2b5fcfbd2b5a5afa749ce9329f558a60ea94faa58f4b1ca7d56f7ab5a5bdab76d5ad2dd9503ead6940eadc356b4b70531fab5a4c7a8dbcfbd236d5a16ad69684ae0356b4b80569fab5a5a7a7e3d5ad1f8d594eb2994fa9cd33ef473453cba79653ea7d8cfb129f55036a0694faaad355a4a7d51819fae4602928d25129f5566e7eb959aaaab5554a7d51d5a3aa53ea8d7d1af29f550fea1f94faa4af495ca7d5225ab5a489298ccfbd26313cdead68f36a46356b4918524fa49e53ea859d0b329f559f67eb90faa0f341e4a7d515d83da53ea864c17d29f540360bb94faa6470754a7d4eb383ee53eaa7ec21129f53d2e0f894faad433f5c955555f82f253ea83ed5ad18ce31f46318c79192a481483e930f164a55cc91d96c11e9259d4b56923119324d0caaf56f38e92216c766558f8afe3f8c7ff8859254943be87785c6a4733ef4ad68ca12262324c91c8c692cea325c7e28f632406563cb7996a127c64aa4ae18f4aa747242c89f93a29e1b1d2442d92a4a59b214c76652c590a63b32965d4c123cd3b3676692caa1a33b3486852a59d9a4a92880c3dd122550161ed89129fbb0fa4489558d87d6244aa60c3e3122556861558912acef101c48950f587ca244a892c40112253b761b589129d87100c4894fb7881a244a911c2b51225501e16489129dc30d844895329a0f64ca2acbd5971dc154fea9f88feaa8f551c47d54eda9da23faabdd57b122538861c68e209db73b6c47d4ef79d7a3bdaa04d40911f55626ac488faa7b745649ed51ffa3fe3ef4a03521dab5a48749115229ab5a48a4911507dab5a41f4911531ba6363eda9a0d3411f6d4866ad69218ad8356b4b6056cbab5a5b2ab4ed5ad2d3942464789522a42b456445d569b83c253ea909d5ad24265a6c90a9495245e5a146ed511d9fae44749554f5d91f2027c7ae50b1a16253ec8ac81d511fe240c92188b91ed24204b109527118a244c96b909106d2242c9da8ec323863b743ce912506493b0e7648ec3211542c60f094faa9e7427ca795679ab5a48c47a58f49286a48ecb3c90b0aa2b2f0c0dc8bc0ad2356b4b484ee19e2640743a4890b1dc223eaa13cecd284d448e89191dd2a2a43d2b12d62512254f1641d95189f5f43acae94fbd9ae23b346b9521bab5a328490193411f6e3ea45a5920b176a421458b8b2d168e5a4c5d8923524365a6cb3a913119323f146348f591772481490f921d2446485c7a397172de744e4b795417ab4e505ab7ed6fd23394ca64868c9f2651480ea7d912117514856ad68f591772421c90a92031f7a2d2c9058bb5210a484cb4d9675240a41f491192171f5e3edc58b8b2d168e5a4c5d89235245e5a148988c692d5a5abcab69231278a59da9cbcfb5272d3ee64768fb8ab5b3f5c61154fb9fae2412954d33f28d65c5c47d535392264d4c954552590764c1a988c179215623b49d39310a8d309fca14924304ae51a2b87d3411f6e516478b8b172b325c3a7e0d36b1171466685588b8a3f7225cb104f35a40a41f47de96731772421c90a8f35242e51d463196ad18f23e7c64a8d4b1a9241cc7e98fab105a47ec9a193ad2331486690c9202aae73ea4b398bb9210e487c5e18bb5229e482c58b95729b8b3c4c74092849c5323fc9218fed25c21944af450898c9a4b82766c8ff1d9a3f5c0f089049ecf53d44864ecd9d9a24147b381d512053d9e76689051ece374484490e310f620e44758ecd120a0b147148f671b8a4ad47e090032a493f0684488eb1d9a24146e28f69122a4ad484090e310e2549c1628f671f8205e495591af29f5) (ReplayFast.packedGroup 6 0x360c45c89a524b2459495093191eb659746ed4f6daa46456492188b92ca359449704ff59fea4c8c4814ff5aa6e549cb4d959b2d46431c7fb952311c2245487a890111fe466485592ef11f239ec97194a12bee227492c92a11fda2434a68971f1fea43047b6559b91fe5a6ca9b95272a46566c47089152156443471796a3299a3b8c9d49405218e243447c90f529a209c4480971f015e40dc1c4839107a9566eb51969b2a6e549ca918d831a26480c13d959b201a4324aaf91bd11fe2d5c5929101218e58f48958de9064a22e470b8e11134a3c44ae68915236e570c9a0907121ea4604181913d1202240c5f495af29da2274b7b90c118e958f6a9b952711fe501488096a32d3609ec8de963d121a5bbca49956121e6436478a90651ba5436647c95911e22597486c8322addf548c48a89a51bd222e2acdd69b2a6e549ca91959b122a26946f488b8ab3709ecb51959b079d54dea9b96a32ddd5506a558f14a587240447f954d233a16cc96184f309ee139caa0553791fe54dc9e891c90eaa1d24b4d8de92102408c95591af279650fc92b95a71e26240484d890323ae45749de8915200620e4983509b8eaa1d2484d85071ba14726aaf93d12d361d6c3a4875523924b8c28195371bd255a443c91e10b92268413d8325225620e445d90df1e722434993962912053ce670b82e928a2245444b8f391126240c2d291d51c25437e79295551e2555a6a91930710fe2454aaf956921be2434a288f2520aa3c4a86fd4ed2302240a8e4d3d10eaa1d243ad969b2abe4724a91930710fe245486f963d121a3b8c7898f2528a13b8e7988ee31171437eb4d84fd2b4e55a482ad33f20aa437c48051c9a7a254dcaaf89a10eaa1d248e48de92d364dfc7898e312c52240a9bfcf311dc622ea8e4c8792d3626843a484fd2b4e472499f8f31120222ec44d90dea7a354dcb4d932312064f4487188eb26fe20e48c48f6b1f723704ad38de310ae4bfa6e0c8ff26464f44a9b969b11d64dfc7dc8903264e24347b590e3107220ec93e91211b825bcc42b890125fe4d746de92b91d71370647f932327a254dcb4d88eb26fe3ee44819327121a09bca8588f9043a4624871883b24fa3c4c8da8f2525da37049e2909b257246cc6e289149b8336f4a288dc09f735a6c47f8903264e2434a8590e3107244848ce953f1b5e3ee4427933928a224529e8c8ff264654dc13d93d11fe23b3483f8e212cb250a4b6c5659acb20c8ab6cd69b2646240cb6c905c9c4323fc84f88f92486243410e8e211eb64f447f88ecd1fee09ec99189032a6e5a6ca878e2f225636f419282e91ed24204aa7891521c23744a28911712025974927917eaa1f23fc921890d26464f447f88ecd20fe5a6ca91883b1206543c6e8885b25725462a87c8ff213e23e4921890d1c424c8c9e88ff11d9a41fc7fb8903224254dcb4d89012a1e424c45d550fad36548c87088b1112e495ca87940b2a9541fe7fb890311fe4484b4d8f6125de23e483f8de3248624347108f692312420448a95a721c25bcc4808f4b2a9752ac8bf507fa5c65a6ca91883911fe41fcad38857204e4b829e8c27b11fe4c8c4818b572a6e5a6c47689a123124f4497192ef1cf650d4aa592e12ca222e4a148322aca322bc32892a0aa97360c46e91b72646240cad78be91eb6490c48688f9043a237448a907111da344c13d947524060c8ca2882e92b86553c53e8dd12d7a552c592554f91f2012c9f453d1ad36237448a88ff11da09ec481953727a224046e883231bd23d04192912f2102385c8e89171121a591c84f88f92a9e5942b23d647258145c647f92432c8e4f6aaa7c04b2a9e087417480c127d201bc0349170a7a35a6c46e891511fe23b413d89032a6e4f441918325225e46f49938e1711f224348e882e92a794f46b4d8d8311ba459498c891520e246dc4768d1304f6354c4819475268223fcad78be922422d5c901953714fa3744a85937d1786552c47c94ab164a3ea45a5920b176a4214b4e93d1225636ec7a083252192385c181830125525ac4b5e53d197d2481448195af1eb22ee49148dd11786421cb60921714fa344ca3a934121ce58f463a890d1c4243cc9e892a92d0a48f49cb9608a6ff4dfc7665537aa6e44fa976ce2f215638c4ad392ecaa6f4c8c48193032d3623fca9b8915260e549446e889710723fc476694d91fee534c42791b524e6409c74992cd25b2037c8d790ca9d272454b4d88dd1d9a213ca9293071072534ca6c89031ba2240499f8dc51e263a4c3008f389b8b5a6c983883911ba549476694d929a6569c6e2553796ae4c8c48188ff2b5e3d64984950b11f251d49a08be92d36360ca9b8d1324060b0415482b322422ee453e8dd1245224045e18f4b210e5b0490b945d11ba4df44d088eb2a9646dc9938b25121a3ea47108b4b24162ed4842969d1cae36bc2c481a323f2060c58b920d165a513a72bd69b11fe240c993890d164a3dac99f92032b5e2d5c47c947526064b9488785d918ea3ffc6fe92a521d63fdc1c48e56a8bb5a6c99189032a6e0b046e889010566259c154950b11f24c0ca91883b10723fc4766945d2d924e344868e2122de4d744808f4b109e3c1caae85cb2aa2557c6dd9284a2df20e4991890305823744480933f2b4e215c9ae56c9ad3623fc4818dd112023fc4766952310724cfc6d796c91ec2)) (q (ReplayFast.packedGroup 6 0x227447f85d92a6e242c23a915b1fe62024a858eeb1dce54fca7a93b325b246bc860890127aa24349ae8daf1cda4cfc47c91f72a4e3bdca3b81a32492564441a88330dee4ad495e936b04963e649978f96a3ef240499f969b204a22e47e089151bc636f488290f523ed4eceb4d889d2a6e242cab5955b256a22e441a8ef72491430647f890b24fe202423a8903218251247ba85d9113a556c9d992630dee567a882d0ed220a0f247eb515b91fe456c6d7811d11f2427c8ce515ba2b6067472593032ae1407eace8fc09c974c8c48188ff22b6392c48a901f11f65a6ca9b890b2596557ca8d8897287217642e992610bb6067476e8e0b25564efc9648e2f0326067c23a950b11f256449b485891fc651fcabb908b256e470477b962ea6d33b7495389032abe546c9c6919d121a36f4139936905c244fc9298327201e0e24b729107261a006c0aa52cba2b63d8480f88fb2a6e242c23a92929c974c8c5f48b5711fe240cad78f592612392c5dc9229033a3d84a3a9341203e23eca9b890b08ea5a6c6c18a7d20e24b2caaf8edd2c224aac953952d12022f048d78ff7087e10e48a78e7d22a245549499087237e459458b8b4b2aee48f471796c12632482c8ec84e31c36344c90b8bb52c1249b4b42969d2cea3d8c796900f1eaa3d9a796d323120623fc7968f132a6e242c8a493bf259238bc0ce8f6108ea49f4a85957911f21694ac88f211c7a5404acad59512193c8647f8ebd2b3a4adc92492e11d3a3c0479090a2a2b7456c8e39121034649cc991890311fe407c47d9537121611d4aaf8edd2c224aac9538901235e4b1c7fb8e7d2c4e46fc8a49718a38f24548ad9121034649cc9918903203e23ec44b88ff2a6e242c23a955f1dba4aaca8d92a7034e471cb1390611fee2404a5e91131cfa4524801515ba2b64c0c9918903203e23eca9b890b08ea5a6ca939405032a3edc76194a1122a40949b08897121a22e4aaf8273201e0f3472793812aed5286a93901f11f65a6c99189032a4652848ad8ec3032a44049819537121611d48b495a12a1623e4b8f89011cfa557c7a095a72aee4aaca7691d922523acc48688b922ae540487089a525c656c4aca944b1eb64b3c7c78f112502003ca9a571f91f63d2cb3e81452a1b071c7c184e92aed456eab8901f11f65a6ca93915b122a4c8c48194a12a4654dc48584752a1a1efcb8f96891201543680f88fb2d36549c8ad89152a464c8c48188ff212622e49719243121a557c76e911d218d456e9918903112e456a80fd01f2a4e543487688ff26464244481955f2556503448a889722b7424c45c540daabe43b47eb940d1dba456aa06d523281a23fc7fb843b223a0ca44869429248622e497094832c59424680f950d2a4e424476e9405033a0664908890b1fea0164a0390b4a423548c85588b92122557c47089152422240ca8588f900924d2c846890d248645c4970864d0df23db474c864724d6562c34995752bd542368468ddf2c6d4526ad390f9229155e648188ff204e55e4b0e4de9ab5a3e7a89fc8df1ed14be648194bd0bfa4be2a9bd5372a4e5a6c7fa90e3227e409448a95231bd222e487096a3120243d47a58fd9237a23e48809181222e06640ca91151206432c9718dcd1f0d5a8ea8596a311f14b8eb2892e32c8d5a8eb4d95372a4e3fd48719091227e37a445c9025122a4604481889d11fe5a8c13d90c7064a3fdc87a843b222e4aacaaf819928b64b0caa690889feb23fcb4d95372a4e3fd498389152a4623b4838827b2406360c68991b72b3644bca8591cf2b9a5144a148f3126d657b4896943514fa570c5ab932312062fa4ad7921ca8a35a6ca9b95271fea4c1c48a952311da09ec89795cd26465a6ca9b95271172542c47c959b25c6548c7fa9307122a23b4838827b2406344c6c191b712062fa48c495af16ae45c4b23890d1eb65144aca821d2b865c5c7028a7d243b3744b5e8901164a557c6dd559bab364c8c481559baa6e549c7fa959b1e624dac90e909f2689487697085d90ba63ffca0b8749254a215c7f1919ca89f513cb565345ad36566c8ac890d11f20874a9b95272a463fd4476920316ae56bc7ac8bb9240a50a4af693451786421c90e8a7d1e624daca1a931b120251d491e8fb5226a4e5c5a68fcb176a421490c9217168e5a4c5d89235260e245413d8df126fa3d6c6f191b1282a38e4acb965d1bea5142acbd69b22b2328448695372a4e548c7fa9307122a23b48388d131b0646dc9f9969126462fa2b2ecf4b1e223c94b2e81832b2e3c541f793949be337c46fb8df92d69566eb4d95372a4e548c7fa88ed04f64ea445c88f92b3659447b68f5b121a0874b4a8e0591f20b04191804b1c0a4fa2b4ad69b1fea54dca9395231172566c7b6890d2d2a59447ad8e3123124df40cc94cf28123c4c3a490ff25495a5640087f51f85566e99189029f0f3d6c7c34ff5a27e23fcb4d95372a4e548c7fa8915134a37a445c4ff5ad465a6ca9b95271fea09ec689959b2d2a431c7fb8ba9240a501488092871cf641ec97788f925c63d846c1949321ea53044808bc12b9a45548a79341248a2c5c5ab96731772421c90e932312062fa4ad794a12bee5b045a595a7242e482c5da90852d3a3db44868ca129a243cc78895c3227a386cb04968524b250a495c832b14fa39f421e93a31ce246da92ccd532a46) (q (ReplayFast.packedGroup 6 0x5a44a1d4f79ad3647ec689542397d22d5c47f89032b5e3d649848b2528ea4d047d48b4b24162eec91492032ae65b0490b8bb52a6e242c23a93032a1a431c5e190852d3a29f499f8c7328462c3c58b8b2d2c125a147bc8ca12486422c97085d12722429673d88411dbe4f6c81392c921494e46a9b890b08ea422c78986af29e9508e901933f120651d49a0969b1b06508c9c88841229239a4a1a97212ada48f4633939718fa513a863c5a728913de6981969b1b064c1498c953717d2240c7bc9537121611d4981950d11fe240cad7947517d2431a7bcd69b1b064c1498c8a7d16ae23fcad78f5926122c94a3a93411f522d2c9058bbb2452480cab996c1242e4cfc485847518e62434921908b25c23de4a1a97211e264ca491e8e7d2ada39a45e18faf20f93de62e8890d248639ec4208e9927b6409c37e90a4a18f2d5c99f9537121611d46398f831082508ca244f8394fa3d649848b2526823ea45a5920b177648a490195732d82485ca1a97211e2648f49f28e7d2ada51c45e195d3aba641f28ccd5b72d36360c71a9305263229f49918be916ae23fc48195af1eb24c248ad8b2528ea4d047d48b4b24162eec91492032ae65b0490b8bb524a2495c99f90c11aa654dc639890b233222e47e08d1322b250d44868ca1247a09cc7da92f524da48bcb6596852cea44c46348c991f8a47645e18f8321965ae48638f7920f63ef487596be9ef3456465094291a2654dc485847511fe3c9494392911b7a44ac1938f79233a58e491197110b125aa2863d3232a6e242c99f925111fe5a6c92b88b923b22f0c8ac8ca117d2240ca3a934116ae456c59292032ae65b04ad78a7d1f8250d491e8fb51f522d2c9058bb524da4bd4b659675245e5a148988c991f8a31a448691991a2656dc6c18e35260a4c647ac9309177648a490b90c11aa631cc98190f923ce431c79291011c8a4f8c6ed9463a8e25afa8ecc47525f2476487c9576ad7f48f4b6a931d24763d6498493411f522d2c9058bbb245255ccb6092171e9248c4b578f3b1f3e3254a4596bf0b1e200ca314e35a4ae5a6c71a924d2a4e424c45c4e35a1ea56dc838906f14fa4c8c5f48b5711fe240cad78f592612456c592947526823ea45a5920b177648a490195732d82485c5da925124ae4cfc8608d532a6e242c23a8c732d36360c71a952722d2548c45c8fc11a2623248ac94352a16328491e8fb525ea49b491796cb2d0a59d48988f6319323f14877858928e652ecb6a8f9b18c64c748ff8c7924763d0c64a9615268648c481a8f491f4e2f0c7438e7d1e2543be87788fe9c6b23fc91190f51e9654dc485847522b638d48a594992076113c88a81830b8e44846d785871ee2068a81dce35076a59f2a4cd32324a243d4adb957b1c6a452c47f8f4b14fa456ca9b890b08ea52642128f150302171c2c49449120640eca6f8f831f161764b035499a646240c92890f52b6e55eca4c8d1311fe41bc86095af28ea2fa4b4d956f0b0e427c8ce556fa6822d5c8ad8b25240655ccb6092a9247a3ed47d48b4b24162ed493692f52d9659d491796852262326463495a124463c440c190712242354c6c188f92b865644b5e90352956068cab792311e2a36bc8ff8f3b1cba4e347a18c95191232847195499ad3647ea928d257267e430447f9323120656bca3a8be92d36360c8ad8b25122a46dc7a590f52b6e3c9c53e92512606488ca4c95271c6a5744689831d2b7a59f2ae8d14b17d22d5c47f89032b5e3d649848b2528ea4d047d48b4b24162eec91492032ae65b0490b8bb52d36360c48a8f4b20de46dc99f8d532a6e242c23a95d114c629948aa968b2e2e50d42708bc322920be49b5908528e64bac7ec969d162e0ed47118b2d1b763224b0493a92bca5a1491c55d196ae23fcad78b2528ea480c48a90712d7a57442c3909f2339526648a907124062d5c8cc8fc11a2650d4a8595d12d794946b4d9257122a4934a93909311713c9e876913b22ff424ca9388b8a4af4c8c481969b112e495c870891521ea56dc8bf8f271fbe3f648608d83236e2274a9b8c73121623fcad7947517d22d5c8ad8b25240641c417c92a92cfa0ed492894991c0243b48b48a7d1a265af4ad690cf2ba14306a9b93231206456c8608901257a438444b9257122a43d47ef83bd2cf94af68ad93232a6e4304480969b12064af489f88b9122a549c71a83c92cf94af695e953f22b64c8ca9b90c112024cfc47f890b24fe2024b4d847512064dac7f99527032a548c8128835122a49ec7a591f7233a4b842c48fe328fe1abc9df94169fe754dc485969b22b22434139915b26464304480933f26d650d495e88ff2a72344c5e1950b11f23fcc23a8c73120656bca3a8be916ae360cabd947728da43b49118a7d2e4243ec9299341247a4e5c5a3957b121a456c59292032ae63d649848fa91696482c5dd922907820ec41c4838d1c6a352478a90eb260a52548c896d5263e4c6287dd159121a4daca14933f2a1623e4ac88f1129563c940c18f13034636bc093919d1e2a3d6c6de8de3071243ec85f546da2b22434139946ca57b23fcb4d915b264654dc8608901267e242c48193030e8e556cad393db121a09cca3692bcaa7f456c991953721822404b4d89031dd62274a7a953f26064ecc95ed13f11722454a93924ca7674c0c486827328d954fe99189032d36) (ReplayFast.packedGroup 6 0x456c5929243121a3bdc70e94e5871a53929cdd323120623fc40187f7204e4b846e38e472525467647f909f0b0e46728d5c8ff2d36495c45c95271e4e56347ee932312064cfca9b890b08ea4b5c8a591ab2736500c853955b211649742c3919ca4bb549c96b8ee1224223e492e80af2a81422e48589032806556c47f969b117211d484592e10c8a42948e186af29e9497647c80af2a4e4b5c8a59121121a3bdc139838924b94e6e8d588ff2d36495c45c952725ae3b848a58f272b1a3f748909251267e54dc48584752646240c8ad909f248623e477b890d015e09cca558f1507124e6c853955b24bb4924b2991ad24a60ba4a16925d030636b4978801d03454e6eb1d8e6d12063ab471893bf0a0e172492492b71cce3a7485151ab91fe5a6c92b88b92a4e4b5c770914b1e4e563487a8ff72242494499f90c11aa654dc48584752646240c5ab915b164a46ac48682732736427c736963b11f23bdc70e8ead1c624efc895942d1e4a060c05290f90346492495b8daf1d3a4ba42e54e31921638c496990f92b4e492495b8ed10d623b2474e89190cea3c7a70ed09f14fa5a6c6c193052632480c99f890b08ea31cc48195af28ea3874aad94bd1b8e391c92492b7270a4a4474e8bc31cca3b448519149236a19cca39948b1e523e7c6fe8d1311c21eb4814539bad36495c45c952725ae4e6c97093231206500ca5e8ee111fe5a6c92b88b92a4e360c79390f5260a4c647fb9121240643046a99537121611d46398b5722b6191480f93a9253e3b7c47c8f6127fe41eca558d131cfa509280fc903297a38748a59537121611d4639969b1c5e4b249558d13203e0ed483d8d491cfa3e7a8d5d323120623fc92192e123561914a4b93daa35723fcb4d925724a246ac689924325c2452c45c8d831e4e43d4982931924064cfc8608d532a6e242c23a8c732646240c5ab915b22fe422c85291c31d5e41ec73e95a11f3d42962e8924321494e6e53e88ff2d36495c45c952725ae3b846c18f2721ea4c1498c932317d22d5c48195af1eb24c248ad8b2528ea4d047d48b4b24162eec91492032ae65b0490b8bb524a24cfc8608d532a6e31cc48591af036a06dca8a8b0d14c6421458b923d2d3a2cb4b6a96752c124c747b19685247644c46348f49193248c479d8c951fa64e6c92191ab1a265bc479488412a163d1ca4656f19e7632547e991c321623abcab68d071f465bc28bfc7470ea6470a9cdcf272b1a4cfca9b890b121a09cc9cd875921f20c8c792942ca7374c8c5f4890328ea4d045ab915b164a480c47f95af1e4e54540da8b0d162e2cb4b04968514fa06dc531969b24ae22e46c190f5260a4c64ac68ff724a243046a99537121611d4a85952725ae452c8908c731dee49249cd88e10f5a3ec29cdc8f9121a09cc9a0915b164a480cab996c11f522d2c9058bb5210a5a74b3a9131193248f4b6a931d24763d249188f3b192a3f4c63492d71dc23d649848bbb2452485c8908d1306464e6c1748f471f3d3c9e92b969b1e4e45fc8f34f27ad36495c79393032b6e488c981969b1b0623fc92b8f271c6a4c1498c9477233247ec8d7920324a24cfc8608d532a6e242c23a8c732646240cad7947517d22d5c8ad8b2522b2490c45c92e10ba61764930908b2b423e7cace95ad1082470c7578e7cab3b341468397210f463b7c964959cab43240c6a58f0129e956de9118e3528ee46648fd91af2b6e5a6c6c19305263229f49918be916ae23fc48195af1eb24c248ad8b2528ea4d047d48b4b24162eec91492032ae65b0490b8bb524a2495c99f90c11aa654dc485847518e6243465095a126d64764a1a9721178648f484293972d3a5824b428fbd1f0643ac94394bd1d0a4704b6a8ead0bae4a4498e92c9277e45e483e55a1a4a223fcb4d925722b64c8c5ab90c114fa38d4adb9477233253f48fd9223121a09ccb1095a11b064c1498c912124064cfc6a9953718e6240cad7947517d22c9445c95272af64a9ca8588f927363e7c954838921d63c546fe949529562f0cac8964522725af2954c8f924465684890920322b62c9492992a91e225644ae194ab2d7a454c18a8d04a73735249cd83ab2956494cac851fba4a24c8c481969b23f6344aa3bd5b72d36360c71a93052632480c92892572182354ca9b93231206456c0ca8183030255eca3b91e7254e4e6c78a93032446452c7cf8f331e224f8c7bb8eab23f6344a755ca7d17d2240ca3a934116ae2c94ab996c1267e242c23a8c7311fe5a6c7558e7d1f822d5c47f95af1eb24c24592947526823ea45a5920b177648a4ab996c1242e2ed4485847518e6210475e94731eca56b49248b171786174c59690852d3e53c49704e7d94fa2fa448195af1eb24c24592947526823ea45a5920b177648a4ab996c1242e2ed499f94351e2648f473e956d1f6a4e5c97a8bc324da5824b6593869d572fa448195af1eb24c24592947526823ea45a5920b177648a490b8bb51d564a1c97c94bd286a2f0c9ed923d210a328497a9690a33356dcb4d8d831c6a4c1498c8a7d26462fa45ab88ff120656bc7ac930922b62c94a3a93411f522d2c9058bbb2452480cab996c1242e2ed4928933f2182354ca9b890b08ea4664a93947723ce4a9c9819223229654348638bc3210a3de4a118eab1e4a4a1ca5e94352e423c449ed923d121a328497a93f32556)))) (q (q (ReplayFast.packedGroup 6 0x48f4b91922f2d0a43b4ac49527269e2f0c44b930b23be242c9da913b2ae65b046a996332ada52f483d942d121a4a6c99d93db015e547c6d796fca85b09cca1693eca0f7225c47095e8aadb549c9a795ef23be31cc4858ffb1206225c5ab88ff1b0655b447095e8aadb4cfc789956d20f62fa448195af164a51d49a08fa91696482c5da90852d3a59d48988c991eb24c245dd9229242e3d8c9cb8ee1260a4c6468996a11f464fb4734942d21d6327cae94e43a4a223ecb4d88ff1c8e556ca93913b1fee4c8c48188972616477c48590ed1c8657bc6c19305263231cc5f48b572b5e3d64984915b164a51d49a08fa91696482c5dd92291ff655ccb6092171aa629fc8a792f90ce25a3c58b969d165a58ec68991eb20f642c496a95151c225a849f68e1723a24ab40dd8dd717823e4cb0483fd2d0a4cac898830f073e37bc6a48c5b26655a8613996a0aa2b344c19290152d430f141d996a11a9254547cf96092d0a4ca2858d0b11daa4d6c809890ca3d7494447d969b2646391caad952723be242c8769489227658ec9da963322b63ca475a8ebd249209fc8f583251c2e384478895471b5e171ab1dc903112e2384af44e47a852494447d90ab22b24fb4139890caab7548c4d288b89def3bdc45c5251a2b623fca9b890b08ea4944480955b2bf6162440185c6aab749444809537121611d4991890311fe5a6c8ad85d9113a3dd4970955b1c8e427cb1d956b1b8e4a4c825851511f222e48768ebd1296549c6d694892d763f24a2455fbaa6e242c47f8f650fee3f8cafd5251a4a24cfc8608d532a6e31cc485932317d22d5c47f89032b5e3d64984915b164a51d49a08fa91696482c5dd92292d36360c9019573176a5b0490b8f2721ea4c1498c91ab285242ac9b591591a2650d44868ca104e64fb453e91d9247a2f0c7da939725ea49b4b0496cb2d0a59d48988c6919323f14ac6952722025014b90946327c956369918be9120651d49a08b5722b62c9490195732d8223fcad7933f2d3646ac9b59435285242ac8ac890d04e64fb453e923d1f6a3ea45a5920b176a49b497a96cb2cea54dc485925123b22f0c9cb96092d0a44c464c8f5926122eec91492171ec632846898d831e4e43d498293192b1a3f748608d5308ea31cc747913925de556ca5e8edb236a3e8c83d956d1da23e7c83e92b71a96352498e869d105247f2977cb5726462fa4481947511fe56bca9b890b18e643046a98f271fba5634b4d8d8321ea4c1498c91ab28524dac8558d1322b22434650933f24a209cc9f691d91786480c9a0943514fa48f49cb96092d0a44e4977909f0b0e456c59295732d823ed47d48b4b24162ed493692f52d9659d48988c991eb24c245dd9229242e3d8c634925708ea3ab472a959125924efc8959141253a488cb3b97212e02322c73591792e2a3cd47749072a273448490188f92272456c59293411f522d2c9058bb5210a5a74a728f5926122eec91495732d82485c90994711bb55646793958d235650a4b4d936b22b2243489c94e504e6328499f94352156344c6c190f5260a4c647ee932317d22d5c47f89032b5e3d64984915b164a51d49a08fa91696482c5dd9229240655ccb609217176a448492890c11aa654dc4858e5522560c9c8768a7d23b248f45e18fb5272e4bd493696092d965a146ed94ab2b2200a401591f4a27344e4b90959124464a2a909d34122b62c94ab996c11f522d2c9058bb5210a5a74b3a913119323f1458b8b2d168e5a4c5d8923529ca4cfca1a8f5926122eec91492171bb6484ca4a94ab015e564453e93f31e6e48946498f3b1f55539677094e49d1f5a6c8d591591942243499f936b286a42ac6898d831e4e43d4982931916ae23fc99189032b5e456c592947526823ea45a5920b24062ed492892572182354ca9b890b08ea31cc5f4914b1d1e200c3fb95ef25ae2c3c8138a7d23b24c0c9118b1725c248f45e1939b165a427c6de8de325ea49b4b0492db11f24a44b65968529ca3a047c151abad36360c79390f5260a4c64901925124ae4cfc8608d532a6e31cc48588ff2646240cad7947516ae456c59288b92a4e46ac87692232cee29f48ce9403213e490c47c890d29ca588474788030fee3fc4587948b204e23847cf92db25b2344c8f28dfcac433c9c8d588ff233a500c921890d04e6588484f969b24ae22e48908ef711f258ec73693231206494475692232606549cac6933f2a6e242c23a915b24924adc7188e9d1c5e4efc85192531cce3c44ac897250b95588647f969b24ae22e4a938f27235659dc8ce9403213e23e4921890d29ca3284b1d8e6d2646240c9288ead1b0643d498293192b1a3f745f48b572b5e3d64984915b164a51d49a08fa91696482c5dd9229240655ccb609217176a44848608d532a6e31cc48583892c4243ac78a8d13162e5254a55913d1ec2564497a926d2daa4b4c89c93f3245e5b2cb48931d277e5a147cf917920fa352c6a4948b178620bc778914d2891467679391ab244643b4981969b24ae22e487a9251218254dc48584752646456c9cd919d2d36360c98293191aa654dc4818be9164a480c485847518e623fcad7947516ae5a6cb1092e1215a3dac68985d92b3a3b948398de8a33b5a6ca9b890b08ea23fc92b88b92a4e46ac98190ed2736467447c8f272cee43d47fb912124a243046a98b572646) (ReplayFast.packedGroup 6 0x4d746d7c8ff1b5e161c7f188f9256a4b84057956b277557a648a915b11ce5a6caf452c5a58a456a9e2d0ab2789456e9918be911fe240cad78b5722b62c949288a7f11f651d4b4d8e471d7a22e444e8f751f36242ca8394592d1e5a748768bc11d5143b692888fb21da391cb4d8ebd117243847ba8f292ab6245487a8f4b2b12531a754cea926462fa45ab88ff1206456c59294752682480caad891524a223ec876969b1c8e3af445c889d1eea3e6c485950728b22c5c59692ad1b065824b428fa9236e542c47c90cd2032486c8824fa9a2622d5c47f95af1eb24c24a3a93411f522d2c9058bbb2452480cab996c1242e41c4485950718e65ab4acc8fc2aa0f200c2c49506a0333ca47419019121a09fc9218e989d534c8c5f4890328ea4d045ab915b164a480cab996c111fe56bc7d48b4b24162ed4aad891520e2494447d90ed255a5a6c75e95231f36242c7ba8f291d52391c53f970922fa1efc7a088f928163db4866970f121a3284022827329363d7ca1b923d2d7a24045e097232b86453c84296cb1e2203247e352adad363af4a918f9b12163dd47948ea92ab624549918be916ae23fc48195af1eb24c248ad8b2528ea4d047d48b4b24162eec9148e4724a229fc47d8d13240643b43df970922fa55cc5da940b1eda3d0447c96c12e1e4ab44868ca1242e00fc022827329363d7ca1b923d12022f04b91914f210a5b2c91796d52cea5a1498e913124763d249188f3b241e478ca304ebd9f36242c7ba925111f6549c75a8ebd1ff6344c876948924913fee9918be922b62c949288a7f16ae240ca3a88ff2b5e3fec7319235245e5a1447d8f9b12163dd47608ebd29e602bc8a7968f2d963ad4b19952718e63ca4b4d8d832ab6459498c891521da41c492595ef2e1e52249568bc12d76492413f90192b82551c71b80272d5d53ce47c858729e53dd6b4d8f752a46549c92888fb23be31cc485955b122a44ec87a8bc126462fa4481947526822d5c8ad8b251ff655ccb6088ff2b5e29fc731914f2d1e48d4b659675245e5a148988c991eb24c247d48b4b24162eec91492171ec63fc472392b51b0643b49da9555286a48f4b6a931d24763d249188f3b192a3f4c98b934724ce46da98bcb5711fe56bc592914f28ea50d491e96d5263a48ec7a49231268656647f185c6ad5f51d49a08b572ae65b04b3a9131193223fcad7923d2daa4c7491d8f4924623cec64a8fd320de31a47ac93091f522d2c9058bbb2452485cb5793172c2a4d0c9129599292a53d4ac09352a277494447d969b1eea548ca93913a9cc7556c48a925111f6549c9258900a46b4d048a78b17165a2d1cb498bb1246a398c6f08bc09eeb5a6c47f8f751f36242c92888fb1c8e1efca05970f20361ee4b2991212646240c8de92d72296492493d8ef7224a09cc4868fed27ba53d277bceeb113a53d477b5125a4a223ec72388ff1eea1efca05970f20363e6c3dc965325ae452c93d890b2646240c8ad91252202171c7f186af236a3fb448682e92b665922892d25111f6391c47f8f750f7e502cb87901b1f361ee4b2992d7229649ec48590ed2242556c48a93231206456c89296250b8e36bc7f195470d5e3c448da949b1fda2432892d69b1eea494447d96530f721efc47f8f9b25ae452c8de8e4728165c3c80d90ed255a556c48a93231206456ca938199224a22e48b58f6d21c259444868f5b293656cc9678dcd0b8e445478885e723e639fc7958e7720d14b5e99189032d3623fc7b591bd1216494447d8e4728165c3c80d90ed255a556c48a92d72ac2549c880819911723db444e9651121a49847ad8273293656cc7888dcd259d3e6e9288e8b1f353dd69288f7512163a2ca8588f89eeb4c8c5f48b5711fe240cad78f592612456c592947526823ea45a5920b177648a490195732d82485c5da925111f643b4b4d8d832ab6459498c89151c8e29fc7ba95272202067445c916b27ee4ab444e923d1f6a5c8c93696cb245e5a1488291b7290e3a2c7cdd50b11f1521e63496751ec641c46898c73290e3e6c7898c5b1e4a385488a8f111be60ca2882d32317d2240ca3a934116ae456c59292032ae65b0447f95af1f6a3ea45a5920b176a49b4b9196cb2cea48bcb4291311932494447d90ed276a3d649848bbb2452485caad891520e2344cb4d8d8322ca4c64882950b12022f0447c914f207a3a2cb6a8fe318e64c74acc923b18c65ab47a48c7924623e927bad25111f6556c48a924b1202453c5e090ed291257bc89d93b520e2480c6899323120651d49a088ff2b5e2fa45ab969b1b0629fc8ad8b2523be3d047ba94fd087644741928329121a327c13e826d296e0f1ca349505236d3dd69918be916ae23fc48195af22b62c94a3a93411f522d2c9059203176a4214b4e914f162e2cb4b04968518d255ccb6096751eb24c245dd9229242e556c48a90711a265a6c6c1916526324aac2e38f6b07921624b769487236a3dd2aadd69b1c8e494447d955b2a4e390c9a788e121da44ecaf7843f087a5b7c955534f9c8e4c8cb4d8f6912054926485925111f643b4b2993b52491390eb4d8e472ab6549c92888fb23be242c8769489276a390c480934f2b124c2c7948eb51d7a3c44924827f235a594c70b8324a6174c8c5f488ff120656bc8ad8b252d36391caad8ffb28ea4d045ab925114fe23ec721890128d6)) (q (ReplayFast.packedGroup 6 0x4c148c092051d6a3baca2c8879120623fcad78b5714fe23eca3a90711a264c0c8908ba91b062c947f390031ee65b84ab18f6b237a3a0c78b88f9121a3c0c934915912163da488591b69dd723ec4818eeb27594776902915b11da477447c9323120650cc47f8f53224548168908ba9240a360c982915b242a51d49a08f2911da42aca918839107643fc95292ff204e24045e1933f28d623fc5ab93232b5e4ad47ac8be928b22ee49149245162e421c5a596c12416485c5da90852d3a59d47b18f4b2ce24c447148ecb119e2c944868ca1236a3c4c9e793c5236e2cb497688f91cf2582453f8fa72d0a59e491291311e76326497d8c951f8a4fcc87e93469e97456c79488ed2a46448498290ff25fe409c4808f4b11fe4c8c5f48bc317524854ad78b571eb22ee484396c128ea4d0441c90ab256a51649228b4b24162ed4842969d2cea4814914921728d64a946c18e2f2b1629fcaaf923d164a4e5cb6a931d2c1248ecb428f49226248c464c8f3b192a3f4ca8588f91e0a3f8c8cd8f169e0b3cec7b1930522b63c144278c5d236e4d0c9a38e8b18e5409e8ad8f2911da548c90a92a510b220e485588ff256a3f8c81392e4a5ff4bfc7fb8900a5ff4a948ad8f2911da548c41c90ab242a21647b592fe9fef3fdca8588f89fef4c147a592a51fee3fc487f915b1e5223b4a9188392a4e485489080af29563a94a9c90e11ed642747ef52a59fe24a948ad509da60a427493283b707624194a73890aa1fb43f46394ff1a2b63ca447695232a4e3fc287fd15b1e5223b447d90ff1d9a2034a9b890aa1ff3ca447d92151c5e456c4768f5311f643fc23a953712153ca690a930522b64c8c7948ee711f654dc485880d08ea55dc9528ff71da646d496891292d7236ec48090791e960514865910f0b9223fc2c485a9204e3f0c9ea52d1a67e4b444804dbb91f64c14a9b890b08ea55dc89490ff1b762402952cecd13424a92773c8ff22b63b9ca9b890b101a3c347668ff71e5248548ad93052a6e242c4068f53264e24347418f251e265bcca6d4f0da2b64c14773953712162034794921513424a947fb88ff23124c9c4868e831e4a3c4c78694db92023d2ca6d4ee79e52456c982921526462fa48388d1328ea4d048908ba9240a360c53f9525121631cc77390e311fe2d5cad78f59177248a483788dd22ca46dc8c49319286a48f47da90492466566492296d5261e2d2c597920b176a487c93696c12d3a59d47b18f552d0a48bcb0492f51782557c7eb5049a60a46f447f95af16ae41c4689947522422ea47f1904926ba24347978e8304e6570cb5e8b252abe4f04b2d8f5d230941be8ad9305242a4c8c5f491211752481487188ff2b5e2d5c7ac8bb9245251d49a08ee72a4620e4a2c92451696482c5da921f2d82485c8378d532a4a242c4068c7314fe3ca48388d131b064a64592968f2d3a59d47b18f531ed650d478b923d2b325b5497a8c67263a48bc63e923b2d0a32647aa8c632d5a47fc63c91b71e8632549628fd32c2a2f0ca7d9342a533456c41c93052532557cb3e92ab120246bc76688592af1438e773915b2a4a242c4069305242a448447590e32a4e20e48de8f6b11f23c5c0578eff278201240d192951b9e3a0c48690a10df6442c2e095309dff456c90a952512163b9c87188ff10723dac78b88eb22b620349828ecd10b23bfcad18901221652047eb83cb2b293b9e794921526464eb4775d15b21c6549c475889d1dd63b9c89088ff204e4d748568daf2b9e24029d6cee71dd64eb444e8a7f17d2456c98290711a2651d48908ba91b0623fc5ab902725c242048c49017213e55acae79429286a243496c904f1d0647348d794db2b862c9421e96bd236d5496745950b11f13ca68ad9305242a4c8c5f490711a2644845d48d831e5254949b5883b2a46438c8db8dd111fe2d5c45c95af113a3ffc4808bc11cf629fcac7890b058209ecaab83251ce2570488a558f91fe456c480958f101a541c952885926b939ee44e915b260a23fc41d936b2a6e39ec971890b2aa63e8492d95011eb6427c48695fb2b6223e4741965b2d6601248cf4fffa2b620ec9b590e3260a23fc45c889d2b5e2d5c6c1952522ca4c648389475268244845d48fd72abe3dac8de8b251ffe23e405790e71216541c7e196ed17863d94a8e50e7aa6e3a2a6e8d15b10764dac982921511f63744a9b8e7b1202242c873880d08ea36ec952955f11fe22e444e95a2a42b4c8c48150d19cf22c948685305a60a245444b932312054c1647f93052b5e4c8c4815305922a456c982890d2d36237490a5305a60a24548ad88dd2bd24c64b4d8d82abd324548ad95e92d363fc4a939306abd357a41399323120623fc48a915b1d264eec4808853258a19c4a13940120523ad47774e9391f63a4c7a7d5371e9d4eee9dd969b26462fa45ab8f59261257a49018bb92452240ca3a9341246649145a5920b176a487cb609217162e24547728eed20e6456c4278d1311fe546caaf8b25165a2d1cb498bb124425a74b0f8d0729f2449c78c8d531e022f0c7cf8c5d2c12503c633968514fe4394a9b8c732d59587e8ad89152a4a57a4139961f05d257f4a009014aa37456c48a9525109e3bac77695e904e64c8c48192ab2a3642cc7d88fb3105a587c1e8942924554eee89088ff2646240c48a915b2d364c1ca938839204e) (q (ReplayFast.packedGroup 2 0x3d3c53f88fb260a47748c0890328ea2fa48388d13240a4c0c8908ba91b06456c47f8b572b5e548c46e89a111d646dc8c490931172549448587450ea24ed480e94351e4a3a0c486929b283a45c47f490d0aa4723fc8c08903240a4c0c8ad95231fd223e484f95252126242caaa9728aa47456ca91883923ba) (ReplayFast.packedGroup 0 0xb4d920522b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000000110102000000000100020002000000002120100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000000110102000000000100020002000000002120100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000000110102000000000100020002000000002120100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 53, 56, 61, 97, 113, 128, 169, 176, 184, 188, 236, 253] 0x2000100000000000110102000000000100020002000000002120100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
