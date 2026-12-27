import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x120890)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e8cc)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xfedf63ea)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1686c929a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe3dc024e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x148689510)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11462126a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1d439833) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd85a9248)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xb613425843) (leaf 0x1418d2)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x109e0c416)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x17def42a6)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xf05d9256)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x157ea8290)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12263d272)) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 43 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 18 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd159b244)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x137e6827e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x103e003fe)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1508f0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1298a2)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1468dc)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11a62d26e)) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xdedb624c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14267d4f8)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x134838)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1578fe)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xf8dea25a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x160eba296)) (leaf 0x1f63cc6d87b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x129e4c276)) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xcd593242)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x134e6227c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x101dfc260)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x16c6d129c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe65c5388)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14be9028a)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x116e2626c)) (leaf 0x1a232462889)) (.fork (leaf 0xee1cc31853) (leaf 0x1de39c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xdc5b124a)) (leaf 0x10e195)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x142854)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10ce12266)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x184f022aa)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf45e1258)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15d6b3294)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x125e44274)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 8 3 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 15 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd4da2246)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a66d4d8)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x107607262)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1776e72a2)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xecdd2254)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e635270)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xe0dba372)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x145683504)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11161b434)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x2bb)) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xfbdf03de)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14c8e8)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12de54278)) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xcb58f240)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x9611421803) (leaf 0x133e6027c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xffdf83ee)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1696cb594)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x128820)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14968b514)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11562326a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1cc31833) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x12581a)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e675282)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10ae0e41a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xf25dd256)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x15a6ad292)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a8c4)) (leaf 0x1e234467851)) (.fork (leaf 0xee19c2b837) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 22 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 28 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 25 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 18 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd2d9e33a)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x140850)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x105e04262)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x151872)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xeadce252)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x150e9a28c)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11c63126e)) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xdfdb836e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x144681286)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x110619430)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x2b3)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xfadee25c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x161ebc576)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12be50278)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1f61ec3983b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 9 7 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 13 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 42 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(start h 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xcf597242)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x136e6627e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x102dfe3fa)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x16f6d729e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe75c738c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14ce92522)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11862926c)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec39853) (leaf 0x1f63cc6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xdd5b324a)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xda1442684b) (leaf 0x14167b4f4)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10de14266)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1568fc)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12d82a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x15e6b5568)) (leaf 0x1fa3ec798db))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13b8c6)) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 8 7 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 15 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 12 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xd65a5348)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13b66f4dc)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x108e0a264)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17a6ed2a4)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee5d53a8)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1488e0)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x139842)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39857) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe2dbe24e)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x146685508)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1358ba)) (leaf 0x19e324638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12f82e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1656c3584)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12fe5827a)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 36 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xca58d240)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13365f27c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xff5f73ec)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x168eca592)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe45c124e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x114e2226a)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61d439833) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd95ab248)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13de74282)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x10a60d418)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x154878)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xf15db256)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1498e2)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12363f272)) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 37 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 22 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 28 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 25 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 18 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd1d9c336)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13866927e)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1318b2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1736df2a0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe9dcc252)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14fe9828c)) (leaf 0x1f63cc718b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b62f26e)) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xdf5b736c)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x142e7e4fa)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10fe18268)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x18c7112ae)) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x12e82c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1616bb574)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13c848)) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3583b) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 9 5 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 16 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 13 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 27 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 50 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xce595242)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13f84e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1025fd3f8)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14f86e)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe6dc638a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe615429813) (leaf 0x14c691520)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11762744c)) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec39863) (leaf 0x1be36c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xdcdb224a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xa213425845) (leaf 0x140e7a284)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10d613266)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x185703604)) (leaf 0xda1ac2684b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf55e3258)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15deb4566)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x126e46274)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 8 5 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 23 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 15 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 12 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 19 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xd5da4246)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x13ae6e4da)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x132834)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x152874)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xeddd4254)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f637270)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12789e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x145e84506)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x111e1c436)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x2bf)) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xfcdf225c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x164ec2582)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13d8ca)) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 10 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(start h 7 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x121812)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13466127c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x130830)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14e8ec)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe5dc4250)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x149e8c516)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13683c)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e61d439833) (leaf 0x1f63cc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xdbdb024a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13f677282)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1338b6)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15587a)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x12c8a8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x125643274)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 15 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 12 4 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x123896)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa212423809) (leaf 0x139e6c280)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x106605262)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x176ee62a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x12a824)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1478de)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1388c0)) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xe05b9370)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x144e82502)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x110e1a432)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x2b7)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xfb5ef3dc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1626bd578)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12ce52278)) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3585b) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(start h 3 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x122894)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13766727e)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1035ff3fc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1706d929e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xe7dc838e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14d693524)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13783e)) (leaf 0x1b633c658c3)) (.fork (leaf 0xe618c29833) (leaf 0x1ee3cc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12681c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xda14426845) (leaf 0x141e7c4f6)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x10e615266)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x188f0a2ac)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xf7de825a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15eeb656a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x128e4a276)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 23 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 20 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124898)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13be704de)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10960b414)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x153876)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12b826)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12163b272)) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xe35bf24e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1448d8)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x113e2026a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xfe5f525e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x165ec4586)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x130e5a27a)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 14 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc9d8c240)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x1021041e831) (leaf 0x132e5e27c)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xff5f725e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x168eca29a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe3dc037e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x148e8a288)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x114621440)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61d439853) (leaf 0x1ee39c5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd8daa248)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xd613425843) (leaf 0x13d673282)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10a60d264)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x17e6f52a6)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf0dda256)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x149862)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x122e3e272)) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 37 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 22 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 14 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd1d9c244)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x137e684ce)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x131832)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x172ede2a0)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe95cb252)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14f69728c)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11ae2e26e)) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xdf5b724c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x142e7e284)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1348b8)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x18bf102ae)) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf95eb25a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1616bb296)) (leaf 0x1f636c5d87b))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x12a64d276)) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 9 5 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xcdd94242)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x134e624c2)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1025fd260)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x16ced229c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe6dc6250)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14c69128a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11762726c)) (leaf 0x1b232462889)) (.fork (leaf 0xee1cc31833) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xdc5b1360)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1428d4)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10ce12422)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1857032aa)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf4de2258)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15deb4294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x126645274)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 8 4 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 19 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xd55a3246)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb212422809) (leaf 0x13ae6e280)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10760740c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1776e75cc)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xed5d3254)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439855) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12781e)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x145e84286)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x111e1c268)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2bd)) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xfc5f13e0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x164ec2298)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13d84a)) (leaf 0x1ba35462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 10 5 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 24 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xcbd9031e)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xc611421803) (leaf 0x133e604be)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1005f93f0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14e86c)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1288a0)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xae15429843) (leaf 0x149e8c288)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x115623444)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ee3cc5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xdb5af24a)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13ee76282)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x133836)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x181efc2a8)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x12c828)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x124e42274)) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 22 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 28 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x123816)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1408d0)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x105e04406)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1518f2)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xeb5cf252)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14785e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x138840)) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xe05b924c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x144e82286)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x110e1a268)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x2b5)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xfb5ef25c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1626bd296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12c651278)) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61ac2d83b) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 16 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 27 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x122814)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x136e664ca)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1035ff260)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x16fed829e)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe7dc8250)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14d69328a)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x118e2a26c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61ec39833) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdd5b3364)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xba13425845) (leaf 0x141e7c284)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x10de14426)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1887092ac)) (leaf 0xb215c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf75e725a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x15eeb6294)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x128649276)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 23 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 15 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 29 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 12 7 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 20 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x124818)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13be70280)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10960b264)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x17aeee2a4)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xeedd63aa)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1398c2)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe2dbe37a)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x144858)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11361f26a)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021c436851) (leaf 0x1f636c5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12f8ae)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x165ec4298)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 14 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xcad8e240)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13365f4bc)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xffdf825e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1696cb29a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe45c1380)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14968b288)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x114e22442)) (leaf 0x19e31c61847)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1ea3cc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd9dac248)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13de744e6)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10ae0e264)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1548f8)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xf1ddc256)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x159eac292)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a844)) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc2b837) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 37 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 22 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 14 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 28 6 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 18 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xd259d338)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1386694d0)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x105603262)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x173ee02a0)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xea5cd252)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215422815) (leaf 0x15069928c)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11be3026e)) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdfdb824c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1438d6)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110619268)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x18ff1862e)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x12e8ac)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13c8c8)) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 24 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xced96242)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13666527e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x102dfe260)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14f8ee)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe75c7250)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14ce9228a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x117e2826c)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc29833) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xdcdb2362)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x14167b284)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10d613424)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15687c)) (leaf 0xf61ac2d84b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf5de4258)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x15e6b5294)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x13b846)) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 8 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 12 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 19 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xd5da4346)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13b66f280)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1328b4)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1528f4)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xee5d5254)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x148860)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11fe38270)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xe25bd24e)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x146685286)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13583a)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x63e)) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xfcdf23e2)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1656c3298)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12f65727a)) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(finish h)⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x121892)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1346614c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1308b0)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x16bed029c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xe65c5250)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x14585a)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1368bc)) (leaf 0x1d232463889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xdbdb035e)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13f6774ec)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10c611266)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1558fa)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xf3de0258)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14a864)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x125643484)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 15 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 12 4 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 19 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd45a1246)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a66d280)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x106e06262)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x176ee65ca)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12a8a4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x152e9e28e)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11de34270)) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe0dba24c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x145683286)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11161b268)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x2b9)) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xfbdf025c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14c868)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12d653278)) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(start h 4 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd0d9a244)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xae12423843) (leaf 0x1376674cc)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x103e00260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x150870)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x129822)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14685c)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1378be)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12689c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14267d284)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10e615428)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15787e)) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xf85e925a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14b866)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12964b276)) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 9 3 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 20 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xd7da8248)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x141852)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x109e0c264)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1538f6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x12b8a6)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x121e3c272)) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe35bf37c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x148689288)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x113e2043e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1d439863) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xfedf625e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14d8ea)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13165b27a)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 14 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 28 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0435987990d5d345e32c865b18b1345637e83e5032e070a689c3c30749344631e86430e1933ce3058cf29a1f18dc31a870c9a1b0a841518c5699e7183462e4cf199e233cc685c24318ad342603285049a0f1bec1e18075033d341619a86c319f5340e22684490de2036c680c0f701f2316a67fc6fb078a01e40cf4cfd878a0e9267dc5750d1a198a67cc3a519ef0a7c14e8c56989f1bfc2fc8c4f0bf533d61db850499e71bc4678830118ae085c1314cf18de20c0403180d299df1bc4180806901a533b614a829318ad33ae5b38b76995732ac4e24ce99956270a673ccab1381339665589be99c732ac4de4c7f98fe235a670cc7f11a9337e63f88d299bb31fc4684cdb98fe233a645cc8b1191336664588c699af322c4624cd59916230a669cc8b118131f663e88aa99a331f44544ccf98fa229a666cc7d1149332e63e88a29993327c44d4cc799122112662cc891085330e64488409983322441f4cbf992a208a647cc8f102532f66478810992332444024c859922200a64cc7f5193232143f34cbb99321f8a65cc6eb089d32de3778428996b1bcc03d8cb3863203a2658c29b18ad32be07686f2995b275c2c689d8995726e463289ba9953059437b4ca78dda321c09a4b938de603a45c980ee994b018c02e4b9b84c62e6c1354ca385160b6c10f82d49943206c40e8c8188961be263dc45900fe1bea63ec89f18c62282645c8bd117e321e37b8133097a1bea641c8ad0e8622ba63fc8cb18d62332646c471015e1bf264ec88b1112217439f885e982321cc06f8874993f327c442887310ea324c64f8c97191222146088835108a215464f8c89192a2214608888710d621b442e885f10a2210c64e883299271cf44244c1190ea21cc41587311059327e64f8c111912211c64b8839192620a46478819191a31fc6418c87191631f463d8b7516e61ea263dcc7b0f6d31f663e87c49917322c3e74c87990e1f72641cc830fd931fe63f87fc991b32344054c119912325c64a8c8f1922216442d8849108a20d441b882b105a209440988051822321464087e50fce1f843ea8c130fa530463fa87ef0fe2038c6084c9f9912325c64a886f10e2217442f8c9b10aa211441b8c9d9046206c396881c9937217c42e87391091326664c87d118be1f4a64ccc810fa9304624686f2991320ec634883c992f32546498826992b325464b8c89190a32043fb87f90fe21f943f387e10faa30443e94c979922201a64acc8f1029324e6498c91191a2022649cc8f102d32463ff8c671001323e4068c61101d323663f8c890ff531fe6418c7f0fd5320e6438c830fb5321e6458c870f99322e6458c8d16e62dc43d34c8d98f61ed2645cc7d0f85322663f8c850fd131fe6418c7f0fb1320e6438c830f95321e6438c8916e22dbc3d24c8998f61eca643cc7d0f81321663f8c810fad31fe6418c7f0f91320e6418c8516de2db43d14c8598f61ec2641cc7d0f7d320663f87c71902320c5b58b690f3d320e63d87ac990331f43dd4c7f98fe32045b68b6b0f41320663d87ae98ff1ef463ec6ed0f7131ee37487aa98f300243b6800a98ef00243b5800a98eb00243b4800a98e700243b3800a98e300243b0800a98df00243a8800a98db001438e800698d7001438d800698d3001438c800698cf001438b800698cb000438a800298c70004389800298c30004388800298bf0004387800298bb1bbc375870898b71bb4374870698b31bac377870498af1ba4376870298ab16640034c538b2e001a628c595000d313e2c98006989b16440034c4b8b1e001a624c4cb000d311e2648006988b131c0034c43898a001a620c4c3000d30fe2608006987b12fc0034c3b8946000a61cc4a1000530de2308006986b117c0034c3388ba001a618c45b000d30be2208002985b10fc0034c2b887a001a614c43b000d309e21c8006984b10dc0034c23886a001a610c433000d307e2188006983b10bc0034c1b885a001a60cc4190005305e20b8002982b10540014c138826000a608c4110005303e003840f00093036003840d0009302e003840b0009302600384090009301e00384070009301600384050009300e001840300013006001840100012ffe00183ff00012ff600183fd00012fee00183fb00012fe600183f900012fde1fa800897eb0f4c0044bf387a200225f8c3cf00112fbe1e6800897db0dec0044beb86f200225f4c32500112f9e191800897cb0c840044be3846a00125f0c23300092f7e118800497bb08bc0024bdb845a00125ecc20f00012f5e106800097ab082c0004bd3841200025e8c20700012f3e1018008979b08040044bcb83fe00225e4c14300092f1e0a08004978b04fc0024bc3827a00125e0c13b00092efe09c8004977b046c0004bbb823200025dcc11700012ede08a8000976b044c0004bb3822200025d8c08f00092ebe0468004975b022c0024bab811200125d4c08700092e9e0428004974b020c0024ba3810200125d0c05b00092e7e02c8004973b015c0024b9b80aa00125ccc05300092e5e0288004972b013c0024b93809a00125c8c04b00092e3e0028023000d2e360028021000d2e2e002801f000d2e26002801d000d2e1e002801b000d2e160028019000d2e0e000801700052e06000801500052dfe000801300052df6000801100052dee000800f00052de6000800d0005) (q (ReplayFast.packedGroup 6 0x1bea72ec1a10df5396e63782049cb3069c37d4e5789ae1bd272ac4dd0de9394e26c86f49ca31abc3804e4f8d661c0263ccc790dcd393635587009c97152437e4e498a0a1be2723c6b50e01391635887009c871ab43804e4181d61bca71ec0e90de538fe1d387009c03072437e4d2d9a5a1bf2649c4910de538a663c83f6999f333c7148893112a222c4448c9d192638a44498c9d1112222c44a84930de621d443c88631c0232344244c938de203fc379887310f2218c7008c8f88fe2122714ce29191e21d44398c93191e21cc71f8e291c7a3804432884b198237946508cbd190a37f465d87df0e461f8271fcc8f10e638a4378885f10c638f47004c9390ba218c6498e009c7b02644244d8d94f6363453e4e3b85a634a416e82d90302060c3854e39829e1bd271bc24b049e315a71ac6f7025632a2719c6f7024e05c46a84e3198f20f841fb4e2f81de1bca716c3550eae0d4a6fecdfd0fe5323e647887c9be337c459d4e2b9be22ce2714cc8f10fd3286650881e9bcb37944174e27805e2e841324e258df601ec0fb8dec9c471be42238e218df214b42844e1f945209ec5154e1d92c214c44b14e1b94f6183c53e4bdf84c62f7c1324e1998da316a70bc99f1936267270ac96f12e225844b189550e9e2532709c6150e19384663d80791c1f147437d4e0d8de2034c39a80d09c1709ac39082669c1301cc6f64da99b52109c3794e0786de380a702c16b0ded380e1aa87550699344e689870099331bc406d872101ad33261e48dec98230dcc1ac4c9b993630440fe86f6982315943794c9b8dfa07b40fa86fb0ad21bca644c6fd03a635fa64bc6fd03a6071464ac199032e315a64fc2eb0c1e1bfa662c6f90a1a1e042844cc78df21af463ec4ab0a09322e37d84b90a56148263fc5d70ba63162657c6f3195e1cbc0794c8385ba0b643854dff9bfe320c63f8c8b19a222ec63e8cc7198a327c64a8c971912226c444889d1092326c60888491116222440d881d016a121c3784c11904620dc608884911162224415882d01ba122c3794c11908a20cc421885710d630444404cc5998a21446648c9d10cd331e6648c9d198e21ac4418c9f1139320e46c88e29bff23dc47a8dff11ca320c4734dff99a222dc66c8ce1192323644704cd199a2324464788831bfe331c4364c919132323c43e887310ea225c44587411111323e6ff886910ce326c700ccc3109937fe6618cc510a5330e6618dff1c02323c6488dfd1931380665088209bff37944184dfd9bfa1bcc3f784270fe137f63f78da90fe137ee4d58c6f135937e64f28c6d13cd37de4f985a113e937d66fa86f3155a0c745554df59556192c5564df39be62c2c34b8b0c9be71bd45858369161937c659b8db3166932fe5ab8c7716b137be5af8c7916c1331e6628857198e379464b8834998b33146f78ca1197d37be6f288329943206c37c881d194234ec3784ded833e1bea6f5c6f90d7a37a625985049bcf1bdc0ba803b1a4937964158c7b1059378e444888b093e127462e4de1944628dc51c8a29145628743ac8a149bbf1bfc14582170569377637b81651782059a6edcc5d18d2316a6ecc7010d7a13ac3594dd78b8e1c326eac5b10b76108c6e48c5d0b7e1c326e9c5bb0b6a312c2118c5c9b9316f46e44dd18df212cc37c86bd0ab6142a6e7cdb31b9b142c37c4dcb8966142a6e4c5c318b930d637d86f308a6124461a85229b8f1be461f8c3d0a0d3716332878f0ccd370e28186f89b830a1c13e8c5a9b7f1bec0d3819f00e6316c0d781ab0e1536f653d8a7d1ade186437f4cb1852e32c26ddc3ab0e0136e61668bdd05a536de37a836302a136d626d86f49b671b1437c4db18d76193435a4daf86b60d7c3854dad8a9e15342a886f10dea00c406a4dab825e067a6d4c0490ded369e04d809f18ad3696199833118ad368e1ae83610e152fd66368bf517e608da6d0c6ff0bf61e3c2fe4d9f8bf21bfa6cecaef0d222bc26cdc6170c3631726ccc77b0c65365e37e81ef1a5936560d881a09b2718fc322870c9b2325840da89629a8f178c6a34d8f967a0f2c59f4d8d8c26184462e4d8b8e8a05a26c4c913125135f625d8d7c9b0f03c43794d8586520db41a64d838bfe1bfa6c0c32906de0d326bfc1c50df935f63668d171af71a043c886849af3133c6bbc4a9094931ce58f8c73164135d63a481c49ae71bcc0f580f29ae31bf40f48d529adf29ec1708a7c9adb1bcc0fb80f29ad703cc3794c7b80fa31ec3794d69949a298a6b3cab718e22ae26aecb411ab9359619483a49ac71d741d64d618a4e1bea6afc46f0df931d663a8b4a9abb31d45a44d5b8d161a243864d59895e31726abc6f706e6349263acb4518ea2d1a6aac50109fe31626a9c6fd031e352a6a8c16d0ded353e4b081ad12c535360e386fc9a97070c37e4d498bba19043194d478bc231626a2cc7507a9350e37e81ef039535060e586fc9a7f0ea43804d3d847e08e462b4d3b80d2113437f4d398dee04c41b78ca89a1709246854d378e0213dc69ac6bf0d5934ce0cc818f032e066c37d8c570da614746328d3189763162697cc63031e066c37d84bb094934b60e5874d038d34ae0ca86fa9a530b7c16d8c5a9a4f1a74692c1670ded348e63c86db0d361b243734d218e021ae43638d189a3f1be425385051a3b15542ac870c9a3716d43c885b89a33) (ReplayFast.packedGroup 6 0xd8c01882629cc339843a28e5e9d4f12e47534f6982e2376a7b3c6f517be3cf47344f658aea197a7b1c10f021a1c2a7b0c56f0af23a527afc313012e0bc26c0cd810ded3d7626884cf18b135de2678d769eb712c462e4c518cce31443304f5989623a8265cc6ff1e9a32e27abc64f0ca231626b0c4530a5a35843c18e9e9e97193c7a54f5582f606046944f538316384a7a8c68d0d1e31727a7c6bd1c853d360348c8199021bc26c5c6f71b1634927a5c5711d793d2636686fa9e8f085c7464f4584523a327a1c701078a3aac7a0c1950326315a79fc17102ea34a279ec17102ea316a79dc0ad06260bc279cc1e903a6073279bc0291ce13cd6128825318ad3cce32a865718b13cc627586f89e5f18ec18186fe9e5b18ec31c86f106c600c41324f2b950e2a246b78a6f14a2296a794cad115c93c9e5688ae099432b1c5518ca09e4b29fc5484f239dae29c2790ca5714e13c7e52b8a6a9e3b28bc5224df79bee286278dca05143137e65028a1e9bf737ec6fc4df192ce25f265fc96713053b3676589509dab24ec4a84ce39276255a665cccb12513b26764890499bf23ac4824ce59d9223fa76cc8eb11fd3b7676d8edd15013b6e76b8edb14d93b5e76b8ed914b13b5e70b8ed7148d385e6568e17146132b66fb8cad143537de6fb8ce519be338c4e74df79bee281a672ced319ca3b544ca4ed39da23b4c4bf4ed19d9e3b444b44ecf9d963b3c4a94ecb9d963b3449e4ecb99963b2c4954ccb99a6332c48a4cd39d92334c4804ca598c22dfc6768ca49d93336c76488ec9afb318404d8063031a01726edc2870b82172c13e8dda97ff2ffc5fd8d7c9af3318c32b84ff1af137ce372845099870fc40f14cd199a2330a6f2ccd110f237946f9889099b7334466d8cbf10f531ce6398df09dc731cc7714edf9dbe3b8a78ccaed15f93c5e5758afc9e2b2bb457d4f1395d62bea788cacd15b93c3e5668ada9e1b2a6c6424f0b94f22a32784ca7715193c1e53c8a8a9e0b29dc5454f03949a2992780ca4f14c53bfe5128a3a9dfb289c51d4efb944a28f277cca2714793bde6668a10995726246554ef5931632aa779c95f12e53bc64ae89729ddf257c4ba4eed9262251a775c933129137fe6ff89209dd337fc48f4cc390f2336a668ccd11986213a668c84b10c933ae5a78cea999f2d346754cd9969e2d4a670cb4d16a53b9e773890899233b9c4834dff9dce37fc4854cdd99ba23ba773cee71922338466c8ccf19a222e2773ccdd11e53b9666e88f099d72d446754c75968631d26f8cb331be13b8e5988df09c572cbc7154ee1965a38aa639cb0918e53b7e5838c729bfb2c146fe4df5960637f265dcb01197532165548c84997b2a9c65e4d67954a359c6fa8ab09acf359c55e4edd94d23b6e52a8ed994863b5e5168e17942e32b66fb8a02999b27546664cd593a6335266bc9d119ad37e64e68cde9bef338c6fb8df9139632b44ed4df99bf227a26fbcdf713ed32ae4cd8caa99d326646744ce7932e339a6fdc99319c9338e76a8ce31bf6264470b89a09bf737ec4d74ed592f63b4e4b28ed1929e3b3e49c8ecd924e3b2e4888ccb91fa334e76488e899b7223c6f24ec99be63b2466d8cd3116222346654ec991b2236a6f9c877197f212c4304cc18fc233026f7c7df198133ae6758def197e2d726f7cdef16c933ae6758df3197e2d6a6f9cdef16c531ce6398b1d1be62c4a639cc73164d37f66fe8b1b1be62c426fecc73164932ee65d8b191be62c3a65dcc73164532166428df5156932166b38ac0997b32f46fa8ab2997b359c55f4ca1994237d45574ca19ace2aea666cccd194232b44f14ca19bf227c2666cdf713fd335666a8ccd195a2782666cdf913dd33566fb89fc99af335c66a8cad13bd33566fc89ec99af37dc4fd4cdf99be335c65689dc99af37e44f54cdf9bee27e2655ccab19be385c4d44cdf9bf626da674cce919be385c4d34cdf9bf626d2673cce719be385c4d24cdf9bf626ca672cce519be385c4d14cdf9bf626c266eccdd19be333c45a8cd699bb236446f4de59bca337466a8ccd1165379646c88dc998333046f28ca1197a321465d8dfc9d8f12d437c4ec5883e00cc3784ec3962a1a7458b4ec18cae12ac27b8e629d7f2a8454f8ebf153e0c0c5504ebf8c761bfa6ebc64b063a1bca6eac5290a5a14bc2958dd50afe317421185b51b92375a67cc701078a33e2709cc63025604726deca7b14fa36f47094ebd98ca16742c2856c9d773184048807500b935de6318d769d73318403c805c9b6336c43804eb798c2018c147805c9a571b2c38086d50da634ac1d24eb585ae1cbc1684eb38ef218ca758c6f90a1a1dcc2854eaf8e020ebc3a683a89d5b0eb43804eab874a1c02754c3af0e013a9e29286fa9d4b148437d4ea38a121be2750c5070df13a7e29186fa9d3b147c37d4e9b98de15aa74cc4df0de93a5e15686fe9d2b31942b64e9398da166a63bcc7707e53a4606b86f09d1f12243784d238c8a348a746cc6504213a2e2fd86fe9d13318c08e4e8785561bfa742c2af0dfd3a0e15886fe9d030ad437f4e7f98e20c9a73ec2b30dfd39ee63584cc9cf3318402e4e7781a61bc273ac0d50de139ce06c86f09ce3317c0124e6f82d21bda736cc6d046d39ae0ab86f49cd3054437a4e6782a61bd2732c1550de9398e63184a49cc3068c37d4e5f834a))) (q (ReplayFast.packedGroup 6 0x2e6e5cd83631e9a0f9437e86f5203241e683c86f8a10707dc654508188f61bca83fc1231e912e863268dad8d961ada7e0c46f08f63f043784b9b87ca0f5c1ee839507362e6c1a48dad07ca357a6d6c2a5054e3d3437e86f11b5a34a4016826117422e5c14186fd0df213cc7a68c83179e39a42a68deaa0fb3b1c733507b8a9a1544734507780f639026d6c6f909e636b42a6855120ee1bd26d6c6f90d7a37ac72486f51d8e00c47448bc11ccd41de018906497370a941538f4d0dfa09ac5cd826317c6316c83b86f10062030c05c86f50df236b483cc4f31bd541de37e907709e61be283bc6fd20ee1bd42a98deaa0ef047c74481210ded41d60928e889727120c6a34e759cea2e4c6dc8c5aa0e7026423f86f2a0e3285451a906f94023c6a809d01303221bea73ac6f301ee01c47174ba79cee2e9c73a4cfd8e02063c67e506d8512028c1879002a0d7243448781870312316a834c31920cf01ec16650659c722f14734506381f603f43855061851608a47a3505f8dea12cc34b8e52a0bb1a5c11e8350a0b70fbc1f28e42a0b3334466d900710e53e66130875504d13a1e37f8e870eb63a5a5e5cf2f1bae0bb43194bcf979e2f2c6924ec598d631727c9c77b1c953b0e7618ae91e3240bc7c94ebf9d863afc7628a39149628cc7cc4cdd998223ec37b86f511ce3f3466e8903122d415e7618f929e1b3afc7864ca19d8a3afc6504cbb9d8632ea6b3cebf1acd3b966608ee49bf73e846fd4cd79f42335a768ccc1202e3b444c14cd59f42335277bcfa11ded32466608c90a0ab330466e4ec9a02e33047644ee799823b9a76bd0171f42330476b8a6a995b33047d09017195937de80b8cc11f4237da766ccc1202e3b32767ccc1202e3b3a76dd0171f42330476d4e17a02e33047d08e171489339680b8cc119c93b4e66090171da5414e80b8cc11da225f2665ccc1202e332a669ccc1202e334a66dccc1202e336a668ccc1202e3342765ccc1202e3b2c4ab4eed9dd23bb2775cee91dd53c8e6608fa1202e3c8a76fcec31dbd31ce7618c729dc73b0c7714dfd9d8637f26facec31be93c467628f109e1f3b147874cbd9d7e32f2642cebf153a3212828cec51591413e7628acaa09b04c472c504b9c2a24d449f50498a7214dc62e50478df21394822c52d1989410e62e8f510afe1a0a820c6f503a638e281fc69d06993a46739871f1d2136d63668fe58d763f9274cc6f51d321dfc6da503d9452376c5154ffd8c723ff281dc279005a09a269dcd3b0df140e6120824718ad40de445849311113f5e37f8a531ade3f5a81ac6fb079204c472e50338c9a3d4433350318dfa07a4700502f9b3a2bda816c57518b940ae37a841b0aae394a814d017198223ec665502786c640961a7876306a1350637e81d31a81408e1b18352a04304c4702501f89d613cc37d819103d2350280ecc7520373b846ae90149bff3a743c28e0ea02713b437c50198a9a1be2774ccc11dd2406447c8def202637fa80ccc911bfd37be7e688e49d8b2b0c3298ac4998322b476388aea02f405c6608ec51bdd405e37a8def006a330280acb5519d5404e66e8ee6a0231bf404a81ef1f75403e0ec8faf1c91403617d83050e15402e18482f0986b1bcc37d8453186a383c2128d309f1b1bf404a8f8ca013088c16d8eb4a00f222c07f8888a00b010432386f2a0070bd417850018de6324e23b847918b130a660f8c2919253ffe37f85771ffb11246cf4ffb9fea1dc47ac4ff9804e00e47384ff786de0d627acc6f90a563d627fac6f90a5612c46e64ff38aba3532620ce4918823a8a7f8c2271d193fbe0158e70985730ac6138e8e9fdb01b47d14feb8a6232727f4c6fd03a635327f3c1ef0de53e665248a6114e63e627f1cfe30df53f963268e509fc71b347534fe18dfa07a46a54fdf921a06144874fdd92c214cc4b14fdb91f63b627ecc6f90a5a111c64e4fd794b637965378a82993b1be4750877d1d4533466688c9d1bc93f5635e86f89fa7019c79e4faf83a63ebc37c4fd1941228727e7c90d09c2243a7e6c90d02f2243a7e5ca7b05d229f27e4c6f5095a138472a4fc795a62b8a7e2cce1199d3f0e49b893e9f8303e43794fbf83de3532618c9610a6a258a6cdca7b1b3629f261bcc3718623a2a7dec18b031a315a7ddc6fd03a635327d6c6f90a563eb27dccc6518ad3ede4b0853712c53ed60eb81d10e153ece6808e749f63375c1898d1b08461bca7cccf0b1e563c3454b8f0f197a3e627d3c5291f4d3a9e37d852b1d4d3ebe25986f49b97074c37a81d91b961be27d6c6f903b2074c6e684ad0de93eae44588890212042c62d4c43988637327d4cc5d19e615f43034fa78a5e1c327d2ca73150d3e8e02f8e789f43271c7b889c89f3f1bf40f78d4a9847308c60d8c929f3b07ac6a94f9b8afa16ea612ce53184a39527cccf1315963e4c7cbcad71f2b2b9c57b4c9f993e316a7c9cedf1bea31d47708ce11aba333a7c6cf8d0df93e462598e569f1f30846158c929f1b074c6cb4f8b8a5a31727c4c1eb0de53e1e49f89549f0b138c72b4f838dfa07440f28d2c9f030dcc1a64f7f8df60f240988e249efb317462a8c4d0cbd3dee7248c311b993de61b186f509661a5c3334d619ac21bea7bbceab078a1bea7bac09d0142315a7b9c69d06a13dc62bb821b0dfd3dbe34e83730b613db62b98ebc9ed7) (q (ReplayFast.packedGroup 6 0x297c7828a7321f62a1c789910b1f2e415a69ac7010baa34d28bbc7010dbe177472650418dea00c4820501594b629d478590fb1e263b7c63a90151aba3b846fa8af715ce42b48858a871e56386c5334fc392de385470e8fc2a093412437c517586c60d3a818c6fd20621cdc7f05173921a138c4874fb79f6e1be28b8ca290b9628aa8b7c96d126a3b528b6c3650cbd311e6128c471ca945ae2f885ed0cc145a633e879b0cfd459e35d8ba0a2cb3cbc7b5516398da31725e1c6fb03d6397c5e18deca2c3031c0648262a2bf1b7c6aa8ba0975b07ac6f64d738de61bec03781eb1ae62eb472f50998dbe42628aec4f709f23162858c30721613e267c48d4aa2b71bdc0f48d38a2b301ec18982cca2af074c37a86c321fd45564c7912b13193b9e77388fb1205454e5208a3f0522176437f51518df21af4724514f8cbe45363cd86609ecb1b0c296852b1ea23d9462e514b892a125c62e4c3b88c61bca617cc2f187631628a4c6f1060200c47065147a1662de28a2c4f50df1450e0bb81730e15444e37c86bf0aae13dc889514194be2bdc5398ae7150e442c856513f91ce337c37a891712323f3447c8ed8a27b1bf405181d31aeb1bf46ba8d4c9f3b3e7437e513ba1e244e65418a851c36299c78f51378522175437f51358bca1982899caf31bf93c460be81831a513bbe37e8d7f0e763802779cef31dde25844b18959129a1d3c4a54cd78d7a1982827c6f90d7a3dea733c7011c861e2c7234f6989661bd476384b11ed2399a786cf0d209d3216642904e9e1f32147874ce799ce335a648cc9112353b9e773891ca09f413c7884ccda09e2b626b3cd6714fe2a5266accd51f423334509513199aa283a828ccd51419359e6b39050997b2a6465e51078162441a897d07308ce1bca896d07308fe1bca895d12b0df215740ef86f0a2571bd42ad86f8976741cc23e86f2a003429437e80a51a9a07bc8004f7d8df21bd425986971ef639546e68c2d188a3df2882cc07220942762ea909ca2230cc48884f939f261bf282fc36320bd41d608f907497732ee45d94fe59fca1c026dacdb50e013fee7fd86f89fe7153c7f94fb1861e3ec27b6c64f1ed93dde279870109ea13947bb4ca58e021aec32686ac9e6f092479b4b7996f232927f8c32f1fe144a6121832b20c1449e2e08dc10b963b12862d0c50df944961b881f11c61448e27784a7099e398a7a5c5d31e95337e7728cdea2430fbc7224dff9bfe1bea88fc6cb1c8d447635f8e44a2372fac385511986560cb462b511789e6390a84ec6df213944566d28e8ca227129c72451118e02194c886510f8df211242ab8deaa21b1b2c68c510b952e32f2884c0451ce139ce37880291ce5441e0598c56a20b3d442588662a20712ac73151018d1a160434050d98df2436472450ff8df2156c25990d9201d43f618a82f0991b029c0548c56a0e741cc64686f09b0f1bcc71787271b0d43ee7868f0ea1f3280450450f7a1d243ac38550f599a6332c6c48fcd11f143ce54190f1a0a22a4c6b34e619cc21bea623cc4718b943be5c68b8b111622247d581030de240dc37950ed959e2b4c5748f191dbe31d480a8d5d1dc240be8178df4a1d728a41428a2aa1d328ac1408a28a1cf28a43ac8a2a9e4b3c94650501b9f9e40f2794cad515d23c645678edf1e5231d457c901aa1cb176414686fea03737d480d50e3808e1bda870c7011c7e1d7c75650a9a1521bda7cdc6411f35437e1f486e30df939ae37a8e6b0e4a399286ec0ff093a1bc286dc47320e61bc2748ce910de143663c28dc2a1af2f8c62d50d58df6252c70e90d392aa25aa82cc6f110be4162868cdf51f2f413c7cb50cf8eea18ca7fec6bf1ff9353e6c88d4f0e1543362ed85df18b13fc6149821704723fc2865c6bd206543265bc8249005242fa863c02904c538564b88e1512962552862ce010e6e352a861c6cb1b6143060548e709e8b0cac7a250bf98ae369c7384c3198c6342a7eecfdd186231726d5c6fb079236aa85ec0a7216942ee4b0904912c542e637a81d31cd142de133875304c936b668b8daca16b01dc73c50b38122024c62b50b185fa1c2a713cbdf1c4e316a857ca8715ee2a5c5738cbd215b413c56b50ab84563ad2854c3731951356e2a58d5aa14f1d4c7414b9b8c9a2e6a852c4830902316271ece3d0e6a3902851c4830df92e6e5cd8c6307ca1bf41c3838f07322e4c23d848309021bcc62c90a30b3a3a542c185871d69428e2418c630902316423786f11ee215c4850c6ff1d021cac742509f97b63ad2707c5631c1d320635d864d213534ee69d8c80a1231bd41b19090a13b13cc35f86b6a137198c3bf8668a13313f484bc6cd0d6d425630d8f512127319c1728c5aa12300c471c4b9b97361bfc1f286fd0dc60e3c1cd847b0906120468b86f90de6175437e84f30d7e1adc36686fb2122389437b509182561bda83fc6bf1c912e6e63183e50dfa1b8c1c3839507360e645cd8b9308de120c24086f118b23f041808f491e66167437e8e950df213cc83f86bd1d121adc763866d0cc5423e2c48e94a11b1bdc01d81e71aa1422e35e86b69f8311bc2428fc117d9422637b8e6f0e4e3812843c4851f823a42842d07b1ef53d361808f6a9e933dc42b88e9697db1bc401683011ce52fa65f48bed0e1541fe37e84f30d7a193435b907f1a512ece5d98e131e91) (ReplayFast.packedGroup 6 0x12e434784b11cf714ac73d515394423be46b48a0114ce28248a98a1d14f629f475f861b1452288477c8d691402299c5049153143a3f2c8d08ebea46328dc78291ed21f6297c7898a73246148ee6c48940a47343c478c52379b123b52762ca7b14fa3f2c7624df19be237ec91acf1b23463c72835ca0b14393b1630d8ec4a4073b548e74cab946647cc52d4eeb91ce415477391f119b644fc8f789451e2226148cc905114423bac77991971dee3bfc6b48a670dea32ac75f8fcb240628748358a091d964692919ca6712b23f0c4c2919920a225544b58efd1442260451b8ce723da28247818a1d1d7d47864a091e0a46342bc82b51e1929643544aa91e0a45f26046734bc380f62f0a916ca731e163cac87d910b1e2642b4915cae715ee48a66fa901ca44f1c048ae8d349da73b4c6fd4f959e2642b47ca9056a44b2bbc3488af09f3717047cd4f0194ba29bc89c8f011505488e0ed8e68a02f12ec8814f378082024c79b4c358de61bec2b1847518693a8e7518ea12256405a910c29905ee028c178521f80f638f290ec47518b1486e78d8f1ca4330a6417b8f3aa42f17047d0521589ce13a462c52138aea19aa908ce3d0de53c9605d80b904c537a637c86c31bd13b6e4b091dd12c545568aa8edb14ce386c7924bad975a1bea907c29905ee3d7a906cc9b2189482e37c86c3241312cc86c4f9d88de11947ce86f2a4031e0c9004c7d8d8631f2903d1dd18b547fe05f91fe9f8b31cc7158fc4a40b3f2c62d920394f60b9453e51678ba2459a900cc09181a47e28ffc0bd1c7144ce57b8ae322664072849ca7b14fa3f2c8498d9aa3fb301c60591f8a3f7301c60584b1206547462ba91d09d2b15c42c28e949897312c7d04fb18b963ec28fccf510d0e35ec2bf84b918b947de25c8d7aa3eb31a462e4edd8d7e1be2650cca10df9479e01391e69bef37dc78e4cc194f60b8c53e4e8f983a3a3a80bcec71cc93e862db876f0b7532860e781e51c0143d62e08c5c991f07946a64f019ade29426c7c52d0a563e9c2df8c5c9f8b31d46ae8fc4a23703047b54ee19dc235725f3c26304ce2f9c88d5153a2a6363c78050159b1e405278ccd8f1e31476e8ed8c8f21e93ca66c78f28a2ab454c64791db22aa32847d0901719823b745484caba2a6363c65550ed9b1e43b2761cd8f1d853afe8a98d8f1d7d40a68ed8c8f2051415e6c790569e3b454c78e4ed1991e476c7684f03a2a63c0a6b4d1531ad13b266478ec89daf454c64791db22aa3b5a6fbcc8f23b637da766cc8f23b63b32767cc8f23b63b3a76dd15323b6323c8aa8eda99cb323c6724ed3991e476c7695053991e476c8294ccb991e476c6654cd3991e334a668cc8f19a136268ed8d889d97476c6478eca9ddb476c7764ee9a3b63ba449889489e47454c8ed8c8f22aa3c8a63acd8f18e935766c78d5ca3e7454c52451f1a3b624ba8f7d1db125947b68a98a4a985730ac2d951eb8c9247a621285b0a3cf00dc73851e58e023aa43a58e3e9f1714ac7c551878056461a70bc2f71ed532b68ed9153191e32b478e8c431c2d40766c78ee32039478e6c78acf1e422a2488590ad227643b2637cc6f0e1547864b689371da9435e2558cd6973f3b5465fccbf19cd445e38086bd222d2ebe5d78b9f21ad477e18b8e28a23b1c042ea911c9887439c50a4d8f9b1e2cf436b8b3e9b1f363c37d4eeba3b624bc7754f1192b638527aacf551e22320a624cc491885477629881b30df5476e4919013124947661b1834ea0971bec4a689592095475e0178279216d47568568ae6a3a716742cf8c58a18f0c0486351d18d1a19a28e7cdf11bf535f603c828f1af9473637e81eb191a352a8e5cc571b4e33dc75c51c99e3e3c928e3c68d2135471616a873305ad3f8637e83eb1fc1470e4b081b112c54706378806706023a428dfc1eb03a602541f281cca37b404c3c686fd07de40c28ddc6fd07d640c28dcc88b1112126c24c870ca36f323c3798875200e334a8a2c36506a141ce62c90cd1d2941661e28e249fc31bf40568fe099b7323c66d9058991f212464790730de545be4a0895522dd404e80991450df92eb603d8baca36b414451051b389de13c462c51b187ca46b266dccdb19a240dc43a51af88ae181a8d6c36306a146ae34187930d092e46082827f1cfd2e665cc8b9f04cd2e5e5cb8b9104cd3b1617286171d89419e1e49066a35328a46e08a2aa34f28dc6f08a29145645c450485c121764696673896b1301468e51491a1a24e28aa8cfc28b18ad46765e48c5aa3372eec6f65141859a1d6c1674ce98c7233a27fecffd0dfd3a0674b8bab1d0133a6224860099cf45546734caba2aa3bcc4ad8cab12de3bdc4c28eff19d235a48288f05144243ec51b8f131496450482b4dfba2aa37ea8ccd15519d13bd68aa8ef4a32f45546554cada2aa32b26fbd1551bed385e8aa8e169f671bc48328fb2a32b1bfc62d8d29043239f26d5cdab03161bea8c9c3c9232301cc1684ec59d8a316a8c7c28b231b087c746518b86021bfa802cda9008a40142da4bbf97822efc7324f1995be33345738f1920ae367457b51138df2112488951898dfa07a46a551878156010473851859d023a0c10c8fd2a3070ed463b51818dfa0f94818517f9d1245f667b8d3ea2f70ca41a9517982620cfa7cbc2f305120bc2780ca091446378477c8a4b1e02)))) (q (q (ReplayFast.packedGroup 6 0x47869598b2b25521d8c6ce8acf15be1be42d08aff0dea280434e929f11ce41547738ee90df6252c70e8ef10dee23ec1b98fcd12062854927894512b225bc77b911b23c211bc95951e18de2217c70b8f4d19b62a3c528924523c246648289153197e24d476a5201a402410a88dd2a7253a30e480b52b396564aa437c8aff253e1bdc8d386f11f3a1bdc1b986fb255e285437e876306621b0c2d086f506c6280434e84492566299c95580312236325a8d3c6fd06660cc437a83630062369c64bcc972172057c86452ab92f21bec70e88e720aa3b9c47d89030dea1bdc7e6924f128a252c4ac896f24a241447748ef319b2288477c8acf06c64aac86a8955245e469c50491ed143a4ad48e78f1b23e64a545398f0b1e563c3c6de8cbd1e023c745148a2b22e23fec2e08f8b207a05c475152b590ba336c92289351da94ace234929d256312ec8e950db99b6436c7dd885ca55f139c27491d2a55b43ec795927ea55724d449f52a98b421bd494f91d8a54f167485252a5997a36f2930d2a314e549ce6469272a2774354917514b9116452c444527b83a649ca673ccd11db12f9e51092a3946e47c27b1c88b1ec622225fbc6f909de31f2838ca8320e22bda94cd24d23e645c478d90bb239d480e37c89351c3a480a94fd29f2532253437d83e512ee1bf457f83e3151e0f5c1a1834917ee437c47390551dce3ba437a8a0125463dac7058f4d00620bf45f58a511a9e3bc466c86f908de491c7a5912d10be2854852847b0906336c63184ef09561bcc43a91b70dee23ec9228cdf200e47bc7e681f71e6e45bc7668945209648bc8e792512262282478d8df9144237848f98ef923da47c452d8a751e162f9c37a8fcd1b3a2b7c4738e1b150e442c7868f1319ce2b9c93d913b19992f9e1e28cf700f6427c89581db22c23ac45f38caf036a498289dcf2122754a8e1f286fd08de1bc2950c28d19060b4a94fc36f0ded4a661f286fd25321aec94dc64d21314a6694c8adf16560f944bb86fd15fe0f8c547869d0692437c6ce86f909ca4a6c378885f0dee3d2c23d90a5202e12ec47d853b253a48ae53388e720aa3b9c66d8cdf0dea3f3492789450de6401c43a91db1282256c70a92511d9649e491791311dd23bcc77a8373142a288477c8e1d0d8628047a68a09234e294450e91ed23e229cc78589351c463fd47679255239e493478d8f2b1e3a442c7808f0d2455427e37986f51cd241948a1815d02be0ee46578d01175e427a94ec6d30b1645a294dc46f0df948b694a922ca5330dbc37b529794ea2a1a781c07b1b0d48ae878922a99ab06cc62d514795de1a4457851858dfe0c048c24b7f96fe2e048a350c996fa2dec8644ef59dea33528cbd19719a93bde77a8ef699b3465c77b4c7598ea3362670cc7519c147b68f68f02a52b47b453051f1a3da297a648cc9123e13b9e77391f0a333261c8cc51ef923247ba949c6d707961bea8bfd17f0e01472e7de91caa2bf17748af521987ce4862751cc9d1d453a563278e949f3b44b47ce5059a0b21bea8dfc18f237d44166059104a10f11bc84386f0a52344ac0f0528f88c61bf280bc651202d463e10a918ea0eb0cb483a4bb997762ee290ec4fb0ca212ec6bb4f019e023f5a617cc19185d37ee85690eca4733c1c87d92389f8b3f146fd523994b629d45438f21247147ae8f5921c9f5712ec707526d911622249368faa9c1f1bec22b8e0ea4531a3c25b91aa9e5308747465187848e461a63ecc7d0df1414e8298dfaa2ab45547944ce79b3a339c57b8b2b24514a364bb922e9cb337b45d28e58a1eb43d4749528b92d632fa93cd27922dd3a4e6798f511d263172673cd5522cd3b467688ce6a5133e9c758528788d211b462c5285982e3162941c4550c0d4a067828a7321f62a1c93fd10b1b7b2b7c5678d9d1f2936266c48ce29b4318ec1808da09f8b24d48294cbb9bea32ec7e24c73a15a2b4c5738ae315ee2bcc6fa8c7298df3684301860522d13a4e2c085751d2537966f28cbc998333046378dbc99bb33748f7513fa27e47ba93ecdf9249947ce51a91f2a4b70f9c92d527b926a1be478e8cad145228ac8b885c1217549e6937896aa4ef404c2758f7e9abb1bdc47d8fcd195938ae4458107111131ae445888918d63eaa639cc73197631d47158cd91aba33aa91fc319247d495e734907d24ad49d631a863f0c6549ce0f781cca4e335847538c5ca4df38744a6526d98da452a935c6fd218a34b404f8c94a4d31bf46cb8eef032e3232933cd091d71499671e86f2a43f487c3794c558afe315434352178afe485a931c96112c6481e0d892069eb73d6c6e2526182c23972915cccd1e2648aa71ec07b03ee38f2821cc0f18123034821525f92c2258c85d81b303623862911c173244549766668ae6a4b70c3c11d9220996f36a465b5259945217145155257a2564362921c03103a6490c862501789ce405a92aca29145645c487a507195ce32f4856524591ce1bd437b88fb1f9a4912644c6fd1b4e3222873d1f321ce41c2929d1971dee48ca625ca7b14fa0b8c173870a98ab31546255251930a4662927c91723dd48fe14f923ea49b28cc8f9524b8e021afc27c8e42a49300c485c4c6b98d6452a923c26f04e2382a922ced91b11490e0ae8e68a483088475a4e6d84e639b291fc077059948f60958e24a473442c5419238a343) (q (ReplayFast.packedGroup 6 0x17542e685d9159e2cac3808a670dee0dbc37a8fcd11ce415447d8903249e1bec4a58ee7128a25647e18ee91de625e49288ef506e6285457f86f9126a1b0c49f90d5245e44c45108ef922ce436c92292031416378450e91ed25574aac1b98a1512f21bec4a589591f86494437c8935127e4354917913114422cac3808a6706de367456f837106d62bfc37e834723fe09241218a8f192a3afc7008ca11c7e3aac87481d517de1c2a955d175234e1bc42248a012555459e4bc86f50dee3f34473905511f6240c92786fb12963b9c4a289591f86494437c8935127e435491791311dd23bcc77a8373142a288477c8acf14ce2bfc37e81ef0de621cc6b08cd1248a480c5058de1143a47b48b39175068a05741b98a1512f21bec4a588e720aa3b9c4a289591f86494437c8935127e4354917913114421b0c533836f1b3a2b7c57f86f50dfa0d1c8ff9249151e1bc475f8ffb24a9459e37b83730d8628541b78a0122ce1bc422492aa9b6b36d437d5249a4921bd26dad2a91b6a1c0427586f8a4570f942ea87009b431bf40cc80a71a95363e2de8d8e9c2b09149074cc194fa0b9c6604d9b980a366a88dcd0b22e930d649f90d499d71c0427e86cd1dba3912901c94b24061bea63acc7519d534ae6d48f6e9d5b325493d4fb39a2e426284fcf1314b6415c53a90aea3d71b7c2408dac9883310437c526f997e49bc7684f1d8a9e33128afc58d0b1645628f0ca83197949ee04a927aa3ff09148ec50fd812e43f28b0d1311441476e5428cbca453065475d4c418892153c6204f9b83ba460a6dcc33106663694859807716f13a561998da5199f33dc85a50b998c23692952cf0f25494ace35d929aa4ff43ec93f52a98d3a4a7c37a8a0115fe4aa495990b91c2e1be46678347047a1bdc1b7836b06e23a546dc82571f36299c91491db0d86458437a8031078a07dc03d81930256384c6f681a91d8e13942988dcd1d4247fc8f051618df6458494d8b2aa2c31bd40188363126a318c1b78e951f9a28543618a8f0d3a239c37d894b09ca38748ff885f22c2325c66d8cdf249e24fc86a915f10ea485c23b856318b235842128f1d18b9476e23d86f2a4531a74500834706de0dac1b88f9b14ce095c11e82430492342c9148cf71eee0dbc37a8fcd0d862a3c01883630d3a42cc03b91db0c7211242a78d991c92375c3238ec71b0e032c84851dba3b64a6c37d83c5032a3ae47128d3b02b641ec83e9150a3b724d4473885f19b6337c927893f200e3ddc50a86c30dea00c45958f430df6252c70e9161192e43548ed8875242e158c6b08c5d08463c72914c47b0de536e61b8836b0dea385c018836304c218ec6cc8dd70c82191c6dc8c632149457e80391daa3ff1bd401883630c7211242a78d991c92191c763907d212247fc0af815d019632ba78ec5cb0c8e346a8edc8e720aa3b9c77489431de625644b78ef71dfe46648288a21146e47b437a91db1daa32fc5048a1d249a4a545398f0b1e56442c6428f1921e23c0478e8f1b11f63b4a7cdc257047a3a5437a86c300620d8c320858b1f3636642d885bb0c7230847b4915f2452318c8f586f3247a1b0c272909f2256491a914c23d0c82162c2dd828104fa1bd41b180311ed216c46108f9b04ae3a5412182491a16318491486f521663ecc89581db03ba1c2c92386fb03ee01d40ca83bb1cbe2fc475652298de610948f591b31eae48a467b8c5d1a563d0c61a523d8df60f140c9923ca2bf120c8af524789ca3e2c7584db98de60c1c12182490dea00c41b18d0b19ee42cc03b8d87019203e407b906320ca316c1dc8db897d7338c93c4c979fea3d648f0d12b1a7638328b0ca2b213e44ac7118ff524a9427e8328e0d1bb634ec7ac4ccf8dea42e470b803125664aa41b18f6b1c16459417e83071b32375c32086470de6333c198833321661bdc1b88f371b4a33dc03b909f22c2361a667c6f5253e476284bc483090242947ab908f8ae2423a70bc2451c2d42e6378846f25671bd41b1929f0dfa4acc01890b922ce425a959c6f90de2112436192a9253e3a549595167a34e1bda84bc6fd03a645d4121926b02ba1bda959d12d08ca11b47ce84690de61bec62c84ab21b244ac6cb86f6a5534aa4959839f0742194c37c86c30b421bd41b1909709e6426436f86fb22ce333c0188f6b1c160c1c17e912d08f61bcc37b8f3700f60dc484f8da5019a39e2667c46f0de1425e95492b307420ccc19886530df21b0c94f86f519121bc42ce859f22ba425a670cce1199d425e7ce862b212e1bea959d2b316564aa43b18d9d159e2b7c37c85a115fe1bd41b18a01253e239c82a8ee71dd2478464b86f110be385c7b58f4d1c1645941838cdb151e0bf45288beb19be491c50a911b0dee49147e68371249e353c4a289411de6256c70a8ef71b42325c42f86f50dee16843788f6b06c6382c8f088fb15fe1be49548b2b25663d348b292472236167c2ce91b30ec62b7c6ce90a52456405a6d0c94d22de24d48cc8ed520a232fc8a9522b8dea385c547847b0ef6151429d89772455446e2cf859d23661e543b186530d861a742c5911b0dee36842c587950666194c69d84470886474c91490f50b9616cc21186f31e6e36940ca8cf71d7536866d08c4f0c1a371c2e585b308461bcc79b81f71b4a065467f8c8718dd371e7a88c5d1b8e46aa64bc46f2565) (ReplayFast.packedGroup 6 0x1bdc47d890324ad4b3649f904b12b63f0a965c6fd03a634b27b3cb8b170a01c469482d2a4131be42ab9208979b36a45e64ba78dea1bc40188ba71ecd49e666d8ee51206493c4a08ecb24f21be2911d2230de9419e1149066a5932bdc80ecdf520394b1e38086df0baa390a962c67115bd38b61b783291c5933066608a7aa5870dac1a8526f9d9e49ba90fc94d20a545b63798875200e339280ecee3203a3b843718ce09fbf243448786f71fbe45b2815c6fb024e38928bbc7010d9645da960cd2921413cc680991891e621bea5e4c2d31bae16c25e0cbc117923972623c175007e362a883c6fd220e3ef48c44d6b8b1619242d84e0b8df21af47504c418c664af62ce90a4a57f08f495f4c7f8d7e3eca89ac3c31a7d332637d813119913f267e48d24979b2f3465452ab99364aaa95fc6f9257e371c3298373226a0d941a951358df24afc38084f30a9a41e436184b30ef6193489a8e42a57f1be436184b306e64afc2688c7f09e246cc2b88f57257a198263fd2bf0df21b0c259854d06e637a42218f5d0ae231fc3298765188131fe37c854d1bd20dcc95f84d108861b0c7ae857109660d4c1b28f570cc14afe1b992bf0eca417432986f90d8612cc330857118fe13bc8524c7f8df21b0c32984b306660cc43b2847b0de6011c2a6877b18fe0dcc6f48f7b0892356437883631e6e382c8598ead04e6392c64d8d6aa57f4afc623847b0de6011c37c84b32582139427886fb03ee40ac1b99022a0573d5c815921f0de14b0637c86c3096615347bd92c106e6408a960cc251caa31742ba879b0cbd311e1b98c4706ca0d4a95fc37306ca0d4a623c47b0de6011c37c86c309660dcc3308571188e13948d986fb03ee408c815921f0de1311e37c86c3096631446e2854d06e63dec8118c46a57b0d9482e876506a535666128d58a57715d48e3507194de41c46fa52b38baa4aca87ecd691e09343617b8d0d21f941be199906ea5733cf40b752b7888637a2751cfcf22e6317295ac4af0d1e3712941c6d319e64a0c7494c45888e143a71ac1f71c69423e327908e9cab1be42568e55188a3ac28d5c4ad248d31be25d91229c7f11246f44d599ea2199c8e88d58979b2f347374c7f847a31fc71f86530df2371e38084f30dbe34d287ac3c723bd38fe63f87011c7e175437c870109e62fbe35f8e449c7f0dcc371834ca2db05fc62d50c38e0217448614c7f847a31fc3b286f91ee20dcc36184b306a60d94330879b0cbd45368a6916c98ff1be47b8837318fe194c36184b320ba198263fcf7106e61be463f86c30966453a700c1f71a7135ae3798de71bba34946808c5b029235ac5d18c98a557321c654516f8a9a3e4a86dc1270351459e37d81f722a5495e7ed8edd9bde493a7acc6f3008e07dc90f4ea595fe37d274ece9d1d4a1e2437d4fff8d863ffa6f0cdb30cc148ce1df870aa17342e48e94dfb94ba2b3c7808a6f21e22a248858f0f1bf541067a88f789883417433051538df60f0c0988deca09b1bec1e1904ca1a7434c9174c1186c630427edccdf1fb647ba8bec3c522f931fe34b8356a43f1bcc18c921ea0df0dcc1a64c7394ce3c0479590f1197a31ca915c30f05e13f96279854d22e12fae49a893f17d61be2722ce450f3a390a7eec6f3012e1bcc0fb807b062639d28b8c7771c953bee50a8eff1df628a45159171144217048288fdd240725ac8cc5243a486480c1f18a8f2486480c86f8fe50dee0dcc9158aff251e41ba901cfe50baa1c02947ccd119b621d4947885ea0df490c7f2922b12ee1bd437b8fcd11ce337c92786fb12964154773894512b23f0c9288a0120a23ba47798ef5142a288477c85cd14ce1754595836f15be367456789770df6252c47390551dce25144ac8fc324a2285437c8935127e4354917913120de49149014ceb8d0e1e0c3414fe5a4863f9437d929f0e021b7c6754fab8df61b4c7d54be7a0a22f9a8d3d0630e16079c07a4e1189763842921c6f506c63f9437a92431c2e469a921cacf24862cac7f28c7f25521bdc8d38aff0b9a299c54786f90d860dbc6ce86fb1c3a252c47390551dce24d44a1895912de3ba47788a011dee13941b98a1515be1bd47e6803111f6240c927893f21aa46648288a211df2454c49a893f0df21b0c70e88e720aa3b9c4a1895912de3ba47788ef709ca153c2248c41208e436492a8ec7208248ca8a9c85f19b6491476a8cbf1412454c50e8de114a247b42f48ebf1eb23b7492b51a788de1bc2820d04112ed490e63f85d5255131fe37d86f90e023f9427e86cd223b1c0436f911ca36f1bc442f91b69b6b37247d352ad959e299c5398f0b25593f967f286fd07ca1be437d8db5202e3f949548c7f0dee490c23686f0a4871bd437e83632486469c0cb81991a160d3a617ca3723d93f9638085d50df61b3437c84eb1fc948b68e78e1d0df141be5058de1143a47b4837922ca2431be47669120a0df41bc8f951219c3a473a76ec17120793eee37e80a31f75490e37a92430df936d637e86fb1b6a48ac1f283ef0e021b3476e91211c8e19646174db59b6a174c6178db50baa2cac38085cd14ce176437b836f0dea3f34473905511f6240c92786fb12963b9c4a289591f863ba4779897924a23bd41b98a1515fe459c64d90db248a1be4901916f0d8648bc8988a0b1442378450e8ef923da2b3c95551679b6a))) (q (q (ReplayFast.packedGroup 6 0x48861f39220a033406483c4e019c021bda6f3cde70ded304611e8c109f370c147cd4d638e02358c75552e58e02393c3cb8e4299ab0a5466a529f81224a7a971c29f0332026c7f65171a2e21bf264fcc9f14f5447e88f8700a5c32e245c28fdea5bf2e3c5c58fde9e073c0c379508183ee420296ec3c7077a450a83fc4a720fd39167228700a5a74b4c37f519b8c9a447a952cacf25492ef65de919aa5b71be4259915d0aae4542952ca671e563f5c952519d9c0a3a148ce52d99c8a1c02942c5a123b136466c890f6a57300ec95c513d8dfa0fac89e5133959e44ca61ccc3925094b5e7b88e96993f29f47e58c9ea2672b4c89952d589e61af4727513395be367489952d3842e3a5a710ce210df14b460a581491ced38862228e20a59f0d8c85b4e859c0a2e54654509585be3a0a85ec0632179492637a83632491314625986bd18a1382635e8e50a58f1aec9634bd18dfa32546468f9e97ef0ccc7014d5b8df213cc37c84b30a9a413a88ad11518ad335603192289b3f194c70150799a7641e27d9c4b30d7a199a5dcc6e30df939ce53a8f0b21f63c4c76f8c751dc237d45d7caf715ce42b48858fc19ade2a1a95bd2b70df12f7637f828b042e39f264cc365069d47966d986bd23c92fb6809818f1a312f8e2c6858b05a13cb638084eb0d9a3462717c6f301fa0c347174fe587ca3f9479686f2973734ec7414f2d88f61bf27f2cfe50ded477693c922e9fcb0f9437e8fe50dfe4acc1f286fd23ba34ec79686f508de1bc479b8399071e0e6c37d92291736315c63290a51af2321c7124b9b8df607dc1c7839b173604ac5f151dd9e5a1bd41f291eb0df941fe2a6907e9fcb19347f24feb9a763fac37c4d5f950a43c27f2cfe51e5a1bd425986f89fcb0f9437e8fe508f61bca7f2cf2d0dea0e3c1cd83e50dfa3f9434f86a31c92357c36686f722cb1bec03d8e609c9334ec80c8e489abf0e6c6af86f11fca4594351869f06023cb437a8399070e0f9437e83dd0eca1be42a68dcd23ba14c45cd86fb1a1606c40da81ad17da0adc64c8e8d17ba3f0264cc6f1060242cc62b8c99175e39ca5f6c6f1042e08648598c5b1a022fb264ccd0b0de20c048598c571ce600a407e8d011b5e08641364fe59fca0f9437e90df0df2422e279908a9f833f0462d4d5f87ca357a7c9d10518b941fe83f86f8a3d747ac37c4fe58dee0f9437e8f2d0dea17842f18f5d0d421aa4353838f0736437c37c90a30a9a3f946a38f930de6129c8918dcd190e14447124f2d9e5a1be27fec6f71e7a316c09490889b5b04c40fb81a89e5b3cb47b88dad1ffa1bc437f86bf0baa0f9437e8c990732120c23d848117721bcc68b8fb31806318c84e86fb0d921bdc79b8c57245234ec6cf86370c6a33546ad8bf69b5b0f946d686f308f61bf25dcc4830902410a66bc4b319ad36b61f286fd090636b25dfcbbf1a5136b637b83e50dfa13cc64c838f0736437c6d686f119023cdc62b86bd0c9a318c6a390990d6e2ee471250439a2e31646a38ebc9b5b0f946af4be380de37b26f3c1711bcd2f6e1b9823d20453ff637f85d51ff9379e0938e04a53f01ac7d14f338d7a3ccc35b51eb89e615346f5516580ee2dfa748c0631d212f2e03b8e789e5b0f9437e8f2d0baa120424186bf1f661d941f183e50dfa13cc37b8f2d0baa1afc5e590df08de1bc48b2848323d611ec3798481225a0e641c7839b1cea38946eb8c871882345c8119123253d2f2e8968bcb21be3cb42ea83e50dfa11ec379834908de1bc435f86f709e60e641c7839b1bce3cb41f292b30df9379e37d8e25205607dc0958de70062342c7cc8c611fda316c5ed8be3090636b475a4bcba1be0f8c79685d507ca1bf42d0847b08de1bc437b8399071e0e6c797912d1796352473a86bf0baa4a6a640c07716fd3cb61f286fd08de0e1c1cc8f2d0dfe1bc485082df17361bfc64080631a1532061808e969e5b0f947968d5f0de13cb67a686fe9933090c1f28c991e5a3202732cec709663992640c6fd19023d3437f4c8188de1bc25d0c6bd17413cb664c82170dfd2e862ee8ba09b071bec2b18dfe988f1bdc1b98c4699331be464c8f710baa085c1f286fd0d76084c5e98c65071e0e6c3b290df1b063cb464086f709e6120c85284810c3a187c79984ab0d6e19bc76090230a762e6434e83732086312433685cb0b75320664090229b070f9437e8c65214a175464c86bb042e3dc46c183e50dfa2f4432b84ab0cc6382435d83e50dfa13cc86f85d50cae1adc3028399071e0e6c75a82e92566425481586f69c1311ec3794c818dfa1aec1b185d51ffa1bc401886f72566193464086fb0cc641f479e815b02ba382266ac483214a12047998b978956198a5ccc36f204532661f286fd0baa11bc5c18b811a1611ec37986f90d7e3194852865b21321bec03d8363225a326437b8b99172e35b264cc3e50dfa1d941cd83990df213cc95986fb0d762e0c6328b81071e3264685912b231a11ec85286f309561bdc03d8dcd205633547304c998de21bec5c18b811a164634896847b0de61bdc03d902b1cc2316c6808c989ceb1bcc37d807b03ee40ac73a4c9997523262624cf7b1892317289ad1350e0138d637b8373008e38d25d1d12b0a9a153c8a486f4a2eb0f948ba52cb8dfa369c9654bab97562e8c1694d3d98ae34f488450a78dfe429c74252579dca) (ReplayFast.packedGroup 6 0x16c2905c6f9088e482a9b5c6fb09ca158c6b050e7a1ce4932969c6f722864222872d0e5226e1c0278dd12d08de352a8f9d24d23e6310c78d518ba3164b4a841c6f7008e0dd484150d79ee2435a8d7c6d3235d3b0e5678ad321da1b8c7615369848a0f8c1ac4d2b8dee35446958e049aaf011c6ab4ffd971e2e2c5c3836f1ff94d9e1f191fea23b11bc3784c7f8baa31fa6e3c7011b8e1e7488e51238dfa448c5c9506d87d641b29b2ccd51b494d8e67083ef18e94d061229340a1bb222c44490ef21ba468a7c8c36506c61bd42ab8f90a6c3303c824535f8ca6198a854c6f7008e42a25d4c39d0712429a964d0ad259144ce56f8f1322652ec67408bb106fa397a5d8cbb1175239f29aec0f9007a03d29add2cd24a14c0e98186f6a1ab07dc0f790d49a7f36ec3b28d3ea6b34ccc3b28bda9a273d046894beb86de4464114833ea48b36cc35e90e0a38b08945ec91c4a5ef4bdc37a513f8c9a422a77ec94d12a9460e0ea83d906ce460a85ec28d18ae325485e4ef99df23bf46218a20a6af4d5c43a8cd1227e49145f55357a6ae217c66d913f248a2faa9abccdd08c630d29aac6ff042a2e225f0c6470b0a474c2d8518d843e46345f08eb49db3336c76c5353842e3d329a8c36325dd4d3e1b18352a69b03dc03880f4a1071bdc0989082a463414477f8a211ad248c25c4cb8f17124b0437f4c358dfa25e461a922e973f240c927528da4a2466461a8976a1ab43549464beb8df224d45f5922f173e063c4bb534b8dfe320c8504bc397861bea746c2431d194d2634e834c9ebf09147af50c78492431a9a3c48109064af498053458d7a19345d24e6d971e2e2473653439fb628226a2c70b0d223512639ca6714a6296c53a8fc11e1e3f5c65e90ad1e2a31ca9a0c3eb204d49f693e8a5aa62737e4989533f8af615bc839529992b225ba989d31325314cf618582d923894cee6d28f80a3eb45cc8fa4db78dea05d40178db6a673468c92653378136369c6859335842e3daa8c8c6ff1a5246448ca4f1d8df213cc78e4dd98d9a3762999c373047a46b2998c23d23594cbe329869d06721a1a996c653190e0cf4340532b9ea233aa5d5c6ff1a52316c5d590a69cdb34a410c8e6c9acb359438053298e0233f43af8d62a33b08947a34ba5a5260f147275303824e05c49814e399d8e38e2820c64d0df2356c35e9040a2a74c6467c504d98ba3d5c8804e858df604c4742904d22a62e948ce52f7805e05d473450e3a1c64bda610cc210b75411e2a79046a64f1be42798dcca64b0ddc714530b84e64c2a991c6690f02199282ec37320b945de6d2865322ed49be49a926ea177470c9364e19a386386485d53218dfe34a48534ed18dee34a4742803b06e23d546a84cbf8d3a0d527edd029126a3b5466d8fdb17d61be465f8ed11db642ec6368fdea63f08f437b837306994c7637c854d256d30fe8e986410b6130f661e8c3ea3af0d8c11e91d6a12b1bfc0339094987f30fc6e6531b83de02540eb81cca6331bec0959058a62f3dc47a8864d0cc54c5623d86fca627310c9265311943a304e9268c1314554c3e49a8ce3251e4912633cedb18cd4c360938e5ca5932b9c78a92c8a61708641344c4190e63cdc42e513395ce44ca652c5d519493cbe1778f2f188137fe37b80411c0148361f2847b0df935961e08d649fdf09247f751178e02193488b514d8d2e4532633ce1d21761bec63391c318b5360e6c1920d1bfd39ee2568e7aa61302dc05a8e96a60f11543068606a60b38dc1a65109813e00a488453038dee38143948d50a2df13948b751f59f9e47d47ef511f8bba447a61ac18f0df224d461a4c7783ae31da980cc590b0641ca8e0c6f101ee47028ced19d0252316a6d1cda306a94bfe7b89072973f1bec4a58e1d173d4bf61468e42a5f701840358e78a0bf00ec6574e31863638c2800c36b06e21c2a823c6f9088a411a8a4d2ef06aa1a7433e4cc788f611bc37986f11e6e331c1f2836308f61bcc23786f124f6065c0cc8da51a160d3a663c6f909021c042418d171b8e1bfc2a1846f0de2074c23d86f30a7e151c88b8d47198e34ec8a44c198b424be61b1803117bd415e96f903ca4ff2b3c53a8f0b1f8249fa5d7ca5b14ea3c2c87d8f13175e415a726cf9f20260e8470486f89a93177424186fd1a92188472683e525f21be2726cd490c4239348098ba10df13936896848317f62ff464986f31f3e1bda88fc6cb223e1e1c72652f98c9a1af488f4c13a49a4a642e08a289a93120c37e86411a920fac122859f0b16304c37b4d498c8211b437884830b3e162c62f8d490dc24be437d8c1904864bcc37b4c198b3e304c37b52f997f62ff464986f309063054896859f0b16190497c85b1047a1bdc609cbfb17fa11b43788c13183230547b7900106a21be4895905ea5f31a7437b8f9f1c061be432983a10d7a3cb297bcc8721514bd66b78a82a5e71bf47de9030a5e3217c060885ca5df0dbc1948354a5db46b495f86f4a5d711bc37852e9848a46b2973c3df20f1408637b836f204141e61888e28a4670ee49195279981a302c803914b0de5325e895854f1afd3e5e1898f96992332444868ee720aa239c4728747121d35666ac86f4a4df49bc37c4d0d847634327fdcffb192d425e2e690969da33b44665cccb24f1477666591dc9cab395437a517da2fa1c02923d2470df1)) (q (ReplayFast.packedGroup 6 0x323472653918c8e1bcc8968e4ca71f0c043784dcf8df61b345fe8c011806410c6a386590b0a0e341c586f909d615bc79986d91c061a7467586890cba1a2c6e7912b225a35fa6e7c6f91b6616746e78c490a52364c610538d8dee0dbc1948fe51c0544e689c92f4a7172974500921aa33f0a3c8cf4fbf8dfa02547df4f4f9e9e1c02718c3c71c614e268038ec926ea4944901928d12ee255493d88e519bd4da61b193689e03299c7805387985e310c8f6538599ce48da9c1d1f5246d47c695191f11887310c50e5381a212315a65ac6f3008632d29bfd12b0a9a35fa8f7c4b30a9a1c046e68dbb23ca0cc47a04e9d89661b0434a914e9cf73d4462e84e11cf53a7e74f92ab1d39417e37980f920bd399e7338e4320263dfa66dccdb23de23ec76c537d926a1be48d2922f1c3a253491b4e39a25638e26ddcdb30d7a36ea909cc5d1ea2484a9bdc64d07c61c029bcc6f7008e07bc6ee53778de621cc81b8ce4a6eb493c6f78cd0a1db33348765373a46e37bc76a50778de607dc83b51678df63d048b3508b86de2fda5e0c6f71eaa42228f4c23d0ca60db48f4834ca1531bdc0f790a8a3d3193c328864d0e020f9485286fca47f0f04115923e97f32fe48e991e8a1af2fac82553559a76370a6b6d10b25ea35b25e9cbd30dfa4d54326870107ca194c7014cff9db248da5e9c6510c9e4292659c0471965363e6c78f8a9a4b1bdc7028d25025200ec6944d6da15a43c4761535586de1bda9b8c6f908921b0c9044da38b4208f43208c209d83255490150d394024a8c8f8903d143a4b7c8e18a092476434a668ccd123de23ec673535b9dda4d6a77bcce317d63bcc7128ef69f87338c5f58ef320963bda639cc730dfd39363298e4c9d9339d476451f1947247c294aca39252947b651c91ec9df328dc94a5131a2623be292bd131144541468288ef8a4df4144511519992da4662917c96d245d324664889429dd332447744ee79dce250a5f5cee71289338e7738ee8a05340a46714ed5a0523b5266fd0291281336e66d8cde9dcb336c7724cd199a2337a99fd33f18b12e065c08bea9d0b3a1437b4ccb999649ba748cb811d21344e689870097c3300c5f0516fa2de1bf2797c6e31e5d4c068e993009c7f38fc37c4dd99b4a3762836c24d20d9355e6ab86f6a337466c3804f5f85123d7a963d2c70e014b5696a87009c6307cc7185109847e4422652cca50e01447e88f8700a2cb4a4c8b251e7815209248f34ffd9ffa1bda69fcd3f0e01460e17f91829cdb0884736508f8b9e423a9b0cc0726c13b2e3798875200e3b2a70ac3e31c29465e5008cd8a51f1934796509992ee23ec64886fb12964264947919724ae3f0a6aac9031c32493a71ec3131c794d6e779935a9def49448cb535ba6b6465a7e1cfc324a1336666c88fb19213366774893512863bcc66c8ef7259a25e46aa92569ceb33447724d5599a2336c43a846310bd3fde1948ff69c5f21d466892569c4b1bec4a58e1d2531386676d92e122e638627e1c94512b23f0a5e5c6f310ea401c764519d851646726ecc7010ca6376284cc94b0df63ba47788ef31c3a24dc4a14ba58c9a2e928b8d12b03a645c283fc12b1aa1344692691f3207a4b7c7e2509d8b1a4272916cecf2459487e50a8a1d21cd48e690d9238a5f74bec62d4e8f98363a3a657cd01195d4c960fd831f264948b6916921e9a1f343c6888d98a13b3dc488a4c7f98fe11ec3794c7f98fe11bc3784c7f98fe1bfc1468fe5213a1bdc79b86f920fe12042418d17213a31bc5c98fd5213141fe37a836300623e6c911907f00ee2dfc03183a1071a429c16e82d92002380a83fc3631fca41fc6d28bcb1a160d3a5e5c48109061b7c27e8c6317263cca714c3711c5131fe240909d18fe1be289ccf21227131fe2418c7ea13b427437b4f5f85ea3d7a84ed07f0902120c68b909d20fe120c2408d171796389437d931908de1bc466a8f3718ad427637f909d0df1389637d83c51c4a321c03d8e6103ee2ecc23d846f0de238bc24186df1fca319414e8331214a35541d88db317e21adc2ea85dd0dfe39d41da831b0df212ac7608d770a761bd499381ad2002368a5e5c46f0de2120c2408d1708f61bec0fb8fe500f60f1483f8bb307420e341d186f9213a2f2c852937126aa35b45e98cff21ad35b66b68bc10b1a3a325e0c4830902345c37c86df0df62f04093908b0c4e188c69553718df611bc3788f371e8135b603d8d011ada00ec9604cff86ca0d3a5e5c46f0de211ec6328bcb1e8141fe83f846f0de141fe23d86f320fe429467f86cd0df64dc436693190ded4dc69b88cd51e961bfa9b8c47b0de641fc8528c6518ae3cdc37b4cffa0fe1b3437d847b214a31947a086f717973cdc379507fa0fe12ac37c507f8d9a1bec23d86f30d461a7c3ce8bb30dee07dc83f8195053e2f2c67f86f9190e342429d8e62a0ff2ecc23d8c630de641fc37a93711fca0d8c685834ea6e31bdc9b88da4a0ff318c36686fb0d461a7c3ce907f1aee12a4643866f0dee199c82c8fe506ca0e84685834ea6e33cdc379507f8d46065466a829f17961bfc69d907f0df14dbe7b88e16a1770dbc8d652c18dfe0a349604fb794ce3f5a729c0330062394a725c77b1c95414e8e790531f6e42ea97aca530dfe3c8497a50858df241f48424e918de23dd4748536d98c63d2c8524c219842) (ReplayFast.packedGroup 6 0x2a3c63090fb18b236f42c2910b26562a1c5f38a729acb194c37f828d1ea235943298f510dfe0a34949837f077e47e46bd869d1ee6321c8a2835b06be2f347ed4d659b763de47fa8f73240231729c4c6f310ea38546dc9389151e491498f9051142a35a48da8f05159e43ec6b2929b182a351a6b2c6ff1ade0a345298b2b1aca36f48858ff51ef62a1c92a92609fb74c8c7b8934aa54b1bfc5678b2b0df6387442f8ee519b62fac712894b1ade299c57f8a530de2358c8708e0325260efc1dc83b506d63a9c49a8f6324aa24fc77f89551ad2480c78291b5254629cc9528a87249a3c3c50e8dbd1412442c7ed8a8f1c2a21ca908c6ff0de24f5c908847b0de64d941e28d62a0a7217c76c86f1246e414a9dec8e51db2336c37a8a0119be4ef2908c6f10dfe11ec3798db914a61bc48cb8a011296217c772927f11ca336c5f58e250dea153437d847b0de6387443a938920a235a48038cdf236e13949eb8b2b15fe367437f8da91ac64c7c50a91b50782385492282cb058e2b7c5478acf242223ec49a8ff5268607bc86a8baf12ee28249e04db99e6e36e293fc6ff0de249fc23d86f318fe4fc293fce0715fe3f3452986ff0de2465c500885f1dca1bec70e847b0de621d45e5900724f6493c49a897717d64b3449f93eb24a244ec8e7905114124f1c6fc91f31ad2296c53a8fc11e163dd47db8e15197a2a3c64290f11e3231fc5954f759c0e2bfc9eb8b2b1eea0914547927e9eeb1bc479b8e0706c62bfc1a7927f06620ccc5478f7519da3a4480153dba7b60d3a9b3d367265e4ba290bc4f306c6098c1328bdf1ee2485a79eca8f24fd485e882921718ba31a479e9084a7e7307c60d8e98a6d30ca49b453f199aa0f146b18f371b493ce65d98f38a7df1bfc6b78a6714a62cac56790fb126a48dc8e78a0b277629cc543910b15fe36f29f6caff1f9a252c37d8a532242282c9dd8baf2666487a5ffc6bd0df64a6c212936b1a8e3d445ff4e9f8df6139422a852d1d3d4fae4a5923711f633929f4c3bb07613a46378809705ea0ccc6d28e9101c22de274dc54b0abe14a474d53858dea23947e79384a627473c98953e78a6e12b46e14e3d9c7a1bca9f2cd8926f94f8e66a8d0aa5f74de497d53e1a3e6296a9efc90326e935466d48c871aa139364a68e4ca7bb337c6f7923aa76f39d486b91991f9a1bd44728cdf276d48c686b8fc324a248c29edd32f06a14ed69da91ce987b30f47bd8c5ca7b3351c35e929aa1b716a42ce8c392539481e16d8d29240e436a620ccd11882336a9b2cf3726c94f5e27986df17414f568cc8e1d2405466691d9198a7a74f0c5d7513394ce367449a8acf14a64df491b8a0927764c445398fb71e5644ca9ded3bd27a325549e453cfa49a4a5296bd3231b664b5a9cfc5a5273d2f9e2d385af17cd4f3673993c314b54f2e9e48cdf12a946664a68955276a46629e4d1a51c324df29dcc94d27721bea9d5ca1d27554f0e50093c2a78f28249dd51f1929a1bec50091b521a647c47e7937d14114f168fa923aa7874f049888fcf246d4f065008a1d2622493482b92369c9b48ec7265393a72631629dfcc1f1836395a976c37325d944ce88590f1215a44ca6b6cacf19ce285452986ff126a36249be8a0927763c1c87d938d246e4c4452d8a751f8235b2986d20726194ef65298a09143a4eec5d790e71a223f3c7e253bba4ae47c29dcc9351f0e4eca857cf13215d4ede4a689550df6480c8cc8e19276b24d491b53b3a6fa38648d24baf8dfe294c5d753b19a8e4a6a9d7cdd70626433a9d6c2bd1bbd4e9e4728cd1274d367e2d785ad06e6367c6754e5da40e397279dc24505e63cea9d5ca0110ea1bcc47286f5249a304c5148a2b21ba3b349d4c27d0b8247d29d3c935127d4e96500887519a21bcc8f892a31412437466f913a9c0f0ca470353a386de45ea9d0c5a121754e7e2d58be7945628545f3539d9a1647629cdc243068e3d0a96ac7010c9a4b529ccca7518913906379807102020c3472053979a160d629cacf730eca0d4a8b4c51122d12efe97b8bbea2d3144c7c5857f22d14e4e3288d769e931af49934c45965631fc594534390ea1bcc50092a323e243749a14c378dfe30dc622538f8df213942988eb09c731be43618cc5193a38e47504e0b9daa473c500921b20ae32b2934c5d50d6d3bf637c893509d624fc77e4fa7a436352e8e18edb235142be857901c9c9b25549be52c994e63c1c54390fb22164b229c8d21b0c36468a624cf2122722a2465e8f0f25913cce4bb86f70dea3f3466e923b261e4df296ccc7f25b1373e8778fdea0870ee41d98eaea4df28249375047a08e1be289fccd5247a315a9c6ced9246e473c50a921b21ba32b25bdcb7b1e82384a601d1cf1c323f126b8ca0b1bf1388671091f897fb1bdc7f28bfd18fe44b46b84bfd97fa300c6a386fb0d9a4e3436f913f0df14e367a5938d18062ff46a38c01208615bc7f286f70dfa1bfc6e786fb0d9a167463286f90d7a13ac79986d90db6312434e86991c062fdc1d093911c9a1bcc8968d4b1afe326c9388fe31ac2108c68d8dc91f4e11946e586f098932ff46018d4718021b3437c84eb1e661b6c36c86bd0b3a410c32c858518ca33ac344865d051a312461086470c7e1bcc7d38dcd225649a2624c65d0df213ac35e856f1f1631247058d3b0ee24e3c7a44e4d8dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x252c379900715fe404c50090911c0e28240db8adf143a4e1c49a89771b3a4f5c47d8d5d1daa4c445958a5d252a29d47858c49126a1bec70e894b15fe1b0c70d8e231fea2a1c92a8f23150632f46428dbc9893294c5678c489e3339a49418a67142a21d442f86f11dca2f2c9ba8beb1c4a4a349ab916119c63bcc77a91310dea3f3447386fb1c3a252c379900715fe404c50090911c0e385450481b715be2a3c50e9387126a25dc6ce8ed52622473c94a8a731e163cac8858c851e323edc56786df1be231ca78cc6c31c464acc7fa92551656486c78c8f0121e139a6941912b2123285443a885f0de23b945e5937517d63894946935722c2338c7798ef522621bd47e688e70df638744a586f3200e280401883632122381c97b8a091cd2419450e938702f2468481e924d252a2ed464f93d711f63c1c5958ed32436461454782f7012e09145d3518594ba29d45438aff221632146de4bb58dea381c5da8f370df62bfc5338e1519ee48145398a8f1e0e2a1c8858c85230a4acc59592aca30b1bfc7db8f3f071a461293fc9351da93ede5958fb721e233347614ed3926a3b4a7e9cba31fa641ea6f8c8fb10be1bc476c8d5d246e43bc93c8df0a13f35a49e38f0721f6427a60dc85f0de249346098a29145648dc13e85c118d6339260fd23721de33927fdd10b1f2b2cac7ca4b8b8d8628a45c582571ff52e2e81e8b8b1452468c12c84470a5a38e2941d28308464a0c60f8c1b24fe3a6437886f3250649fc79b84211e9646cc60b92831eea108493f8f4b0de2465c6028c0724aa285477f836325de36743798c1f121e30749598e9b0902316480b84bb24f61b4c320929d21b61a6c34c85cd1c2a30e46cc868b0c6e343a93dca010de21bcc93d897710be3b945e5887526ea2fac47d916d24763c4492891b506c64bbc79b927f2736484260bcc1718c23d5c62c84ab01221b0c82c829f216a321c684853b2205305e6d291d9247a342a74cc6f50a9a3a6460b84cf1e9631648d9931ca50711ec37886f31e6e4a0c37d927f0d864c641e2807b19ee398467c92830df61bc4379807b078a39847bf8adf1e6e4c6467b9059024e217c7728bcb10ea4dd486b81f7129a49fc9768a151b3a2bfc8cb8a011f9a00c41b18f3912ee494482891b527b636e41988da5159e2944859929f245235a482f893518b646a469d8ec524be23ec63692a322da41247838e4d246e38e45049311239e13cc52d921b16564e6267cc6f50a9a12cc67c8da51a0a4d549144cf98df631fc67c5355a0924d529edcc7f19f14a0e23d927f25061bd47a5921d21494bb611e92eca50749fc7a5885f1dca21d43788bcb26ea2fac37990071c0e465c5008fcd26660d8c93d8a1512ee4a0c70d85cd09021b4c2c58641260e23ec7a8916d27b64d9c9ee8a8f1e22494482891b51af6194c65f929d097233cc92a8607185e146c4bb885f1dca21d43788bcb26ea2fac379900722da4f7478892511c0e49fc95984e5140230e491c854d1c9548e643a885f0de21bcc80388e723ba282450e8b2b15fe380c87092a90552095449a8a5114522b3c91693c7249a48e2941c77b24fe3d2c70392b31b3a12048529211202d35ee2c586d3260e3d448fc8d7b0b4e12e49414c39982e30e47ab8d7a999f369419980911a12333a9cdc6f11c2a2a3c80384e50d86217c60b853d1eba31644738c630956477467b8a09270e28749cd8cf9066236948599266a42323ec5009333142a1bc4379927b12ee217c772887517964dd45f58fcd200e48447889251236a465c8288e15151e3cdc56f8b2b1c3a2bfc6d48c171eba31644738c6323ba33dc5049387143a4e6c67c81f726ca37647198acf14a202447f691a91dd54e6e4738b2b15fe252c89091f3252a4ab2908d23b11f6339293fd27f183e306c37f86f12422108421186f319aa3cdc9b2939b26ca33548ec8d0b18c648f49f8924527614e6e37a854d09664efc74c8365099e0d3c1aa8d0b247a0a3492293b127353dd69998373047a1bd42a684b3228a4efa908c6fb1c3a252c93f8c1f121e30744458c05180e495460d8a530dfe1bc48cb8a0110be3b9490886fb1c3a252c93f8c1f121e30744458c05180e495452986ff0de2465c500885f1dca4ccc7038a150842108c77f88fb0de621d45e58d6922da49ec927923b126a25dc5f58f1122764fac9288a09278e4c4452d8a751eea3c2c70a8db919022a3c8ec92451a164fbc63193b0a4231bd4472854d0966487466d93bf1d322fac1b28c171c4a23ec703905d1db2285491d84231dfe255437988751ad2480c76691b525164a8c5048a1d249a296c53a8fc11e1636e457f834f197e0914547910b190a368c7db924521e23c649d88b2a9b47162c6d1527fa4fe1bd4259854d0de21bfc1808da9051a48441e28dbb08f61bcc93281f719aa4d9403d830d06363ddc6b183b11ab63d248208e49076a0ecc98b834f1cfa342c70192071eaa04ac8469000a4db4b7c93652118dfe48446b78a6724fe1bd42a684b315fe217c77288e519b62fac3788a53232e280437d894b1c4a3874272921d271249fc37a86fb243a139470e885f1dca239466d8beb1c4a252c37f92111ade299c2a68aff0de2294c8cb8a01084a4dac2b188fb1ea2381c6cf8bff142a2cac56792a50ca60ccc6dc8873274e255477d92031ad23c146b282451a16) (q (ReplayFast.packedGroup 6 0x4c3c5048aff232e414450a91b5270e287437a8363006236745678adf1cd642bc87d8a511e26407457b8ae7215a442c795924d145228ac6068c05171e3da47e99246970f1bd49ac8700a61f239c43a8cd1126a24fc4bb930f23494486668923b11f6339a7adcbc90de6385438053d18dc64ba292fc8750de6439c92f924c99cb3b944818edd19ca4f749e84e29878e38a28e8c6c323a23d447ad53e596561bfc5298d6f27ca4b225e4c46f0de1497e86e8fc4977f2efc92f51aba4364d848e1903ca7cb24d49f24bc798ae369408f8e12a2c73f3c8b991629e57299c7958ef914e539ae5338f091e0a29cc6b78a51278d310e66993729df33be46219294977f222c24f8888a5ef1bd479f92f7177e39ac6948bc703514b2689893eb1ad24b22912ca15141228745339051236a4fac6b48a73159e299c78490fb244a3afa607c94d142a299c726923714124c4450e929514e63caa7c9cc05181a1b0c22385f71f2542be5678a1514ce28249f58a1d14e64054784924d21f648965678b85180a48948574c078a9a301c60791aaa15f3b148574c3b83ee30ea5f1cbe317914bf67de8f7ea1cb439497e53b590be336c76c923b22761bc437d8e1d12961bcc43a9007276a448490f4e65a28639925c6d1cf21cf282c50e90e6a6c3258c9b08960971f2e3c5c691a8980b30146039254981b30346079254970b2e145c391a8a7d728049e353bb9b524eec3788ccb08f638f2665c47b19961bd49f58701258e1b7c2a691170bc2178c7ae93f3182a32de65b842b1be6356c65c91ea99974ccc66593eb0e021b7c88b85e10bc64b1c37f84f30de200c41808e6f20323d748b88bb31ced39be9f587011cde1b7c88b8ccb1b521bc435e93bb258e439421184251a8e318c25586ff1b161a7457f885f1dca4a3447d89031dba435c2798ba10c9a294c7e68b2911ce3b648cc83010062465c2118a8f140241446b49281278e4e7c79992171afa342a6c5c6ff0602362c8d6817502e23cfc6858063232a39f463493169997305437893eb258e1bfc18080310e0213cc9dd86df1cde445c37981f715fe217c772928d11f6240c76e90d719c62fac7798fcd22da466477a900710ea2e845478d47199640646bc92ad1c19332e5298fcd10be239c66591311ad2280462252ad82923542622c6ff14a62ca49e392809cdf4fac963870109e64eec36f93450d7a36a4098836f276610947378c4521ca17746a38c630dfe3cfc1b78e03235a342c03c833b05a1311638086df1c894ece6d48e010de54a369f587010dbe4e4a9ddd3eb0df61c0436f93938e021b3496a53b5a76a282a963c70109e619349635281959e299c6b79280987b1b0c2a684b3263a4aec61e93929dbb3b7466d5163a2c63f7a941c4771e9631629f5c47b0de24fac7ac928327d61bc46d493bb251a1bd437992651a1b1bfc14684b3032606548098f371a164d941808f411e8e479410b82b91c9239f2946ce07142a4a0c43a885f0de23b945e5937517d64fac49a92cd251a404c0c78d0d27761bd44bb86f3200e24fc4729029276645849ad9131096615340c981951b524c747588f4b1eba23ec7258515129a3b546018a0b243e4e1c50e9295188a4ab437a84b30a9a1b0c7bd8f371a1645dc1a783651efa4efc72a8e92a55b2bfc71e8a8f25594eee94193eb0de2064c0ca90910de5343642f86f111f645b2848cf3721214fae9f5837310be3b9443a86f117964dd45f58e2519c63bcc941928d1dea1bec70e894b0de6401c57f8e1f047a3cdc976933317ee343437f8a5311ca2b3c547893519be40a476a928b226235a499d8977239e282c9dd8dbd1bf20ca498f4df995be36749eb8b2b175e49345008df89b7b2b3c57f8a671c0e35bc78290fb14e62a1c8858c451b794b0696082191fbd4cee0cc933aa7d74fac7118e69142a217c77288750de22f2c9ba8beb1c4a338c7799283251a3bd437d8e1d12961bcc8038aff1892239466f89551c0e2b7c9eb88fb1656367447286f114a61bcc803887510be385454789351daa4a2c8988d69159e280452993c7141228745d7924d21ce28a451593a91da5312637893eb0de63cdc5298e231cd2217c772887517964dd45f58e2519c63bcc941928d1dea1bec70e894b1f9a0d8c7038c49126a24fc47d895522da48dc94591311ad23cf48098199032e45dc88d4f3d92ee473c505921f2776296c5958e070dfe1bcc57f8e151e794fae37d8e691e964faa711ca0114ce388c37f8d6f14a6217c77288750de22f2c9ba8beb1c4a338c7799283251a3bd48288d691e0a1bec78c8e070de63854547894b200e239466f89551c3a2bfc49a8ed525164f1c5398a872216321463f8b2b1b794f6690e93d89c4739a437d8f4b27d748748524f198de21bcc70a8a8f1f9a299c734885f1dca21d43788bcb26ea2fac7128ce31de64a0c9468ef50df638744a586f3200e2bfc50083631e6e381c82889351e3224fc37f8a5312aa35bc6b48f0518924fac59586ff1ade294c533928b278e29cc543910b190a36f2624d21d074219346ad86cd27b232fc21091f8a12336949ce4f199c0e3d2c90e836309661534809931d1d6231647ae8421248e34148ec8cbf048645a464a8e4a9cd34a0c7348f19142a21d442f86f11dca2f2c9ba8beb1c4a4a349ab916119c63bcc77a91310dea3f3447386fb1c3a) (ReplayFast.packedGroup 6 0x12cc3618bd30d22198a725cc651c9536e63808f7f1c0e1bec3808b871b720a3475086fe9b732b3c38083e3151e36e437f8d6f14ce25dc37d920d10ea39d447d890326ea2fac7129251179224d449f913b14a63dfc1ee83d70de63cdc894923f27d629cc543910b215a285484c91311ad23c1487d8e1d12962cac57f8ec321e23f5c87391cf26d211bc42f523f878248fc8558bc118ad36e65c38ea10df52f061b7812d17814c7e5008fd0a05b4adc7bd8f5d1eae356272ac7011e6e33dc7a586c30966153495b8de91ef63d7469d92291b4a342c9ce834f06ca45346128e5520593dfe23d8f7ea0df3cdc37f828d06e608f4023831920de4c7c1a883311b7236941af835b21660e4c1c4806300ee4c9485382dd05b2469a7bfcf7f1b3a2e1c2598acf1792465c56f854d0e0225dc53386f310ea385479b8e75151e301c1e281f715fe3e8c7a5925309de4292929c70117921bcc79b9253247a33dc4a68b871efe301c70a8f59244a1b0c79b84b30a9a1c0414693651eee37a47a185f7048645341a7522594a2280457f8a8f10ea39d46ce919715be15345958977126a38fc6f4885f1a762f2c91493751b4a4e7486b893f11ca49444aa91b7279248927d1c6ff051a0c049b28fa323ca24d47a18eab1d523ddc4728ee70486463410b8d0d076a0ecc7248dcd19a20d3c73e8e291ece4b3449f835b1eaa320c7ef925120c606b472d93e51e0602fc8db5253970e3d2c60384b30a9a1394725ceb1256e14547ae8e4a980f1c045e486f31c2a2a3c43a8e751b3a2b3c8cb8adf165625dc53388fb12064dd45f58e2524a2301c37f8a531ade2bfc964913b126a24fa603c97710ea39d43808bc90de638545c386fb11f6240c9ba8beb19c6252c70e8ef1151e3dfc6ce8acf15be2cac95f86c3142a280457f84e51c3a24d47ec8c07127e494a89fc6fb1e6e44fa7bfc47b0e020f743b28b87096615345e486f31e6e3dfc1e281f700f638e491e8cf723161c043b28f7f1c7235da8c5c6ff060233549f18c57231e3d1c10b918b202645f48158e5f176236cc1d98c5b0076417c932830d05722f7469d8f251b8606b46d7518b8dfe085c18086f300f607dc1e284b30a9a462c6d983851c9240ac5d88bdd1a02316c15c8bf0a3171bfc18086f300f607dc8c58ddf1a760ae4662926500764c346944bf1807641da71cc6f31efe01ec0fb8701078a2f2479b8b8709661534272921d1d421bfc1468cd52446319485252238e023d0462b8d3f025636cc0d485311b993dfe43a8e750e020f8c5478d9d170e2b3c8cb8adf165625dc53386fb1d421bfc52988fb1ade240c9ba8beb1c4a494449a893f22762bfc9645253a4aa494a72ec94d126a4f0a6bbcf4b1aee13bc8524d778e022f243798b871e9612cc79b923d19ee01ec0fb83c50a9a428c6f492b71d6234ec7ab8c59176648a46bb905f1a16315c643918d1cb93a867a5921d21494da6379900710ea45b49b95383a706473a9e2cb8f278a44ea5c3c47b170e4da4098870106520f045e486f303ee01ec79b8ea10e022e1c194836f1c062e1c37987010dea0dbc5e48f3726d201ec0fb813107820f741eb8f7f0e020f5c1ee8bc90dea2e1c1e083290de63cdc9b4807b03ee04c41b18031244613945cc82431e8206a42988e391a7611245f8829f07062f1c8bf8ec7271e44ac83d8e0d02ee0bf412b825b225a1c2c681822317e92fc679b870104863d041eb83dd06c600c4194913524522fc46858b7b1d8e4e3c895907b1c1a0bf48a14f7f9efe459c81a839720ce2e041868bf325a53a8637f828d225233547a0916718ae06a489a84e516f614c46d98ec71b9a3a8469d8ba2a6d311ec4bb88e720aa21d46688beb0dea3f343808b8706de4da437d84e506c64bbc918923b1e2249445e49197227644c470e894b06521bcc49a9237239e282c92b9387159e00c45478b2b14ce2bfc9ac8b99142a487c7958ef9221629cc8568f091bf643ec76190f11fae2e2c500921aa5df1b8c977523190ea23ec6734d399b5234e27d1c701051a3cdc9b291d904863d0a848d23d26692e1e23d8b869f370d847cd53e3a47a4f8a857ce6d24c53d6e23793ba970f1bd43808bc90de62e1c37d923d1eb61bfc79b9334999711bc6654f5b97922e1c37d8f59142a25dc473905510ea3344379807b03ee1c041e2923d1eb62a3c56f86f51656299c5678d9d15fe42bc79b909119ee335404881951f46294482f902b235248145009230a15f2bfc6ce8bc9170e1bec7ac897711ce415443a8cd121ae49443798701247a3f0c7ad8a8f15be1bd47e68b2b21be3cdc5009051266a29446b490af1c9a23ec673533599aa0c04685933518ad2e1e7ad8a8f11ce415443a8cd117d61bcc56f8b2b0e022f244bb8a67170e4bb437f8a531ade2b3c6ce8aff232e24d449f92cd24a24b2489d935727e14bb65c38f5b151e21d45e486f3200e25dc8cb92ed126a280447d8a1511ce41546688beb259a49448da9051127e2bfc6ce8e1d15be1bd47e68b2b19ce36248d28a09244a4e1c528846f2502217c77c922d21cd2e1e5c386ff1ade294c6ce8acf1c3a3d6c54788e720aa338c43a8cd117d63bcc56f86f51f9a2cac4bb8a6722423c449288ef5261e2bfc9644b87970e2f243798a010e02437c70e8f5b151e239c82a887519a22fac37a8fcd165625dc8908f1124a2))) (q (q (ReplayFast.packedGroup 6 0x4c9c5de8dc70de607bc37d807b177a0cc46dc91ca9b8f371c1808f3718ae2f5c6ca9190a23b11bc3784cc79702331c37a52eba5d6447423d8b81262a1c0419883331b4e1bec0c7876503d207347d7912b0de6150c85e4db99e6e1bca88ec47b223942f6198833321792e9616090a6a23b4c54380911d09661534272833106662e0437990bd08de1bc285ecf37217a325437f86c3199d44765c08cc70de94c5698a86df09e644745d284b30a9a36e45c08cef0df6445c63f9314a22f371c88b86ff0bc617846be8f5d1ab6446c0c58f389ab7356c8658c991a16318c5c94cefa62a193435e8c7f1e594c5638093151b72381a98ac7011b722e0498a86ff1e9633bc37d818f263a46cc23d8c5f22a61bca98ecba5262a1bfc7a58b810e0233bc37d931d09661b0c2a68f7b1b7233f414f8f771ab219448524d59974a3d2c7ae86c3096615346dc8d591932342c63190a499df2e9498a86ff1e9648748524f77970236e4380911d23b2090c1248ead08f61bca98acd9d15be2cac380911d262a2a3c6dc8acf1702299c6b7828d208624d467e8f771dda1bec4a58e1d1de211bc42f8ee51dce4a6467788e519b624fc4aa92031dea0c047fa8db30d8649147578a53032e06641df8d0b15fe380c1a792c906d60d7c9458f631daa21cc79b8f9719293fd670e89351dca3b9c94c8eed1de2239466d893f12aa480c77a8d9d1b7232dc56f9315151e2e94259854d1b9a3dec7fa85290a5e495457f8e030d3a0dcc75f928b1f3630242bf91691a6a16fc6268e9d1b1e364c36886dd18f13e6e7c591731f353afe50a8eff159e299c8b08c2f1d7e43e450e4d358b661e542db4cef88de36e4380828d1eee44745d284b30a9a2e040e9803123b2090c1248c9521c233d45d98cee9f2f4eb47a350cb984a432a88ec46f0de14c566dc9315048a447436f84f30c9a3e5c37f8d35241e11ec3794f979b722e0498a80a3048a3e5c23d86f2a62b11bc378511d8e02447470a847b0de52e9637a8cc7170136e623d8b8107ca1c0435e84f307de36e45d281bf0de64c545d68b8107ca3dfc3804bad975a321c88b8d7917254c563798b8107ca1c0435e84f307de36e45d281c1037e06e437a83631fde4c545d6812b1b8e1bfc67886f31b7201ec5c083e50e021af427983ef174a06fc0dc86f506c606f498a8dc70dfe4bdc88b913705a60c3475a8bad025639845e181c11fde36dc1ed83e11d72342c62b821f18b635cc0b0902299e31bc40188cf09d73153c35e84f31d7234ec78e8505036a399298acb8107ca3dfc3804db997020f943808f7f0df53fbe0208fee9c630dc4718534d8632011c9a64f9b91f633fa659c07719652f2643a88fb19cd400e1448245200532960fc92e6970311ec5c086bd09e61b7c6528bc91f3644a46dc86f31eb24c545c090a327b244fc8914ca58dfe175496c53159f362e0437a86df262a32949d093bb0c8e381c85d92d50b4219ec33a85b0a7434ccc37a4ca5a62a2e0436f86f51f3636e42798bc90de601ec1b18f37194a1bcc98a86f51f364e845e48db91eb201ec0fb8b810dbe193435e83c906de13cc8728f5b25aa4ecc33a8be31e7e3492652c6ff194a4acc7fb824322cd4c5698a8b8127a21b7c2798fe5194a1bfc6b78f9b222e44dc5298f7f129a2ca454788e720aa1bd47e68db902620f241b78bc912ee299c37988751eb248c48048cd11c9a24d45f58fc3209648dc928913127d635a45398f05150e442c64292b9239e282c90f8fd721e2333457f8ec2a57307dc76d92b924c54f4637a8f9b06de4f4437a8f9b06de4dbc97453bb9f3636e49dd8c3b1a714dbe5e4936f0dfe0bd414486f517021af47cd836f1b723f943ab92d50ce2385c1b18031269e3dc419d935f20fa05c479f91931c4d4dbe37a8f9b06de4f4437a8bc926de2e0432686bd1f3613cc934867126460d947168ca4996f11bc9dd4f9b88f63e6c6dc8bc91eb22e0463f91238dbe13cc851864d194a445c96a85e3224611bc31186270cf219cc6108cb70b6136560938d949f372e0427986df1f3621d473a88e719a22fac37a8fcd17021b7c279923124763c446718ef312ee494477a8db9268a193435e8bc91eb228543798a671ade4394567909114a628048288d691e0a3d6c5949393222e2534726895527d629cc5438f0f22661bcc0fb8e3d1fba457c31286291bcd44ce54791329f371bfc63f8ca49eb70d8c5e486f31e6e2e0432684f30d7a1b7c8728db9268a3d6403d81f71fca4d947ad8f9b19aa4cd465f9285170604ac0c98be3178e3b426f3cda91ede379a848cf370dbe4acc8488ca49eff1b8c7f293929b7336e463f8b809b732e0436f93930df52e0623d870117021bfc1468db91efe0f045c3854d17921bcc0fb807b19aa44a42598f37227e13949114b8188f636e47bf8b870e022f2437981f700f62e0472a8bc90de63cdc7bf8db917021c041948b870a9a13942598e4b211633da725ce4b1a253956664923d202639525c0cdb90de601ec0fb8f7f02621c041e08b8717923cdc5c08db900f61c047bf83c1170e153489a83971b5a12cc9c75135970e1c0427290a317923cdc6dc807b1efe0ca41e0854d226a1394194854d1b660e146d68531271e327476384a71a76110c7098c5924523ee289ad1351e8212cc7254b81999248f48b38397032a342c5c08f451ee2) (ReplayFast.packedGroup 6 0x187c52d8c3714ea4954543910b1e1a33ec8f18c5d276e486a61ec677184230f29dbd1731f894b6697593d70e0232dc1f290df214625dc57f8641165636745008cd9151e2b7c96c93b70dfe294c23d86f310ea401c73a8ce5243a23ec8668903219e4dd442f8beb22da4f74788925120a235a486e93b714a6280466c92eb27ae1c0465b83e512ee437c85192d908f621d473a8ce511f6240c9ba8beb0c82487486690cf10be1bcc803916d27ba3c4492890511ad2120462c8c650b163cdc37f8adf0eca2bfc50a8b2b1b3a2a3c8408cd51e82315c0958e131a56051c5e288e5126a40a49e48a09278e287480d8a5b159e39ca86ec94b227628249e390dd14b62b3c73950dd942a24d49e1501b9402493480d90dc99cb4bac9eb8701196e0f94851847b0de64edc37f848119ca4edc37f92eb27ae1c0437d847b0de63cdc56f8c63266a23949e64ce598b2319489f53b7a5d64f5c3808cb707ca437c85192d909023d5c56f897715fe12cc2a68641142a2cac6ce8a0119b22a3c36185cd1e963a84237847b1b3231647ae86fb129a217c37988751cc612dc47d8ee5179645b48038edd276e33948da92a714a2434c5678a0120a228548da8a09270e397480a52a78bea141296ccadf25b2168456f92eb27ae1c0465b83e50966190436185cd254e1bec23d86f31e6e49fc472936d266a407426784d51e5e41647b5501d940233644bb92eb254e4f5c2e6846f10be3b942ce847b10ea2f2c9ba8beb209649448288a511ad228548da86f3200e153437d894d1c361b0c57f84b31656367454790a50c3e194473184b711f630dc92a8ce5254628247838a1d249a296c53a8a8722163c34789901d15ee2b9c56790aca4ff285450092eb27ae1c0465b83e512ee4a9c86f85cd08de217c772859d08f621d45e5937517d6412c92891b519b2414437990070a9a1bec4a68e1b1656334c66f89552792282450e93871c9229448f88f0724fe4adc7ae52d9a5b2487495e52d98b424b6479b86ff06024bac9eb8701196e1d9437d908119aa4f344728f4d18324cd410b812b0326384c5e3814720fe00ec62d83c51cb14f3682a92eb27ae1c0465b90df14a60f944bb8aff165636745008cd9151e2b3c23d8875246233445f5904b24a241446b493cca5b311ec37953cd929a294c37f8a15140224d49dc8a09278e4f3282ccf71229d49fe528846f10be1b0c2ce897715fe12cc2a68a1514022a3c852861f0ca2398c25b88fb186e344492a8a5b14ea2a1c8858f0d21da43c489c921b24fe300a724d2eb27ae1c0465b92a70b3a11ec37d86f31e6e1b0c259854d060233547249059256e3d7282cd2eb27ae1c042ce85a10eca429463186511cc633b462b8c87042e3d1c82c82bf070a0ada65bd2eb27ae1c047038cb6998f3f3c7054cb7a5d6162c32093d70e0232dc66384ef09e213948e986fb1ede380c96c9365212e1bfa96cc47b0de5331e6638fcd196e2b7c57f92eb0b16190450a93d716561c046ce8a0119b22a3c96c8cc7196e4bac2c5864127ae1c0488e8cc7196e12cc2a692eb0b1619049eb87010d86333c36184b325d64f5c380928521663cdc0fb8d08a16711ec3794ccf9ede46b4701824304923d04667847b0de5447637f911d1ede380c9b2847b0de54b6637d894b1c3a1b4c90e846f11f6217c7728903249e2fac94c92d90dfe294c18092bd1ede2fdc8d682430492342c0318acf205a42cc75692d112ee24d48449251127e321c828913b1c1e35a450493c722da4f4a816c47b0de54b6690e92a7212d447697593d70e024a149b2847b0de5331e65b92eb0b1619049eb8701198e447427784f109ca474c37d8f6f25b24bac88e84ef09e2474c84b52d98dfe4d94701511d89062394237847b236e21d4663885f196e2b7c259854d25d6162c32093d716561c046ce911d0b3a4b6497593d70e0216842ce8cc71e6e12cc2a681f7205a4bac9eb870108de217c663900708f621d479b8a0119b24d946f6818f265137b697593d70a9a1c042d0834f1bda294c56788e520aa336c5f58cdf1e222b7c57f8a15165636745008a8f12ee49448288d69269223ec9de894d253a145c8f7502d8dfe1b0c684834f0d2e40b296cc6fb243a429288ecf6f11f6447447292eb27ae4b6437f8a511e96427c90e8ebaa13f4bac70d86c327ae1c042598b2b1b3a2a3c567909ea23b1bec90e911d140233644728cdb200e21d466f905517d63c44760905114a635a457f8a8f159e4e944bb90bd1c054e965298a151402239482a8cdb17d63c4476091b5129644ec9d28a0927562eba88ecf4b1d77120462c509f99b6401c66f894d12aa41545f58f111e6e2bfc2a68a0119b2427c4bb818f199e380a84fca151402494482893c91412397484f52a7a43a4a9a684c59d0a9a194c6d28c6123a63d7473184bb190e34226f6c4b30d8645342fb8de89a130cc46d28f4100ea34246f683911d754b6638093651c0547be1e2828d23dd331e23d86f29d9f30b472b4ec18df6252c70e8ec09abb23ec6ae8fc512c2258c9b0921b0a7249528d5ca1510ea1bcc8d5938ca1bb285443a86f3249a304c86e8ecea5d74bac2798cc70dfe1afc2ea86df25b1331e23d92eb198e447480c84f3262a194c35e86df21ca12cc2a68b810de607bc04a905f268a1af43298f2d27b20e8462f8e94a68b1bec6be934500f6)) (q (ReplayFast.packedGroup 6 0x1bd484186fb25d64afc37f830109661534023823d06e64f5c3808d8527460f94906916f17661a5c64d8e531bba4c2c6574cd588f61bca9b6ccb725d64f5c38093590dea32dc9b68cd5243a4bac36984e51c3a011c80392bf0dfe294c472905515be387c11e837327ae2cac3808d9d140233645478aff20de437c3b283e5241a428c5e4835312ee38bc43a88fb219a1a5c5678beb1eb2252c74f8e2524a241446b48c251d4e252c43a8e1d151e11a442f93dd227624d450493c726d249f47394ea79eae3164237854110be3a9c9ee913b14124f1c7398a5b257a3d84989917318b9309637a92eb21461b4c259854d184a45bc64d92ab09023f24826506f8dea32dc97592bf27ae41bc3805173a2e63b3293ed1cf24f94b5e96b866699ab4bac9eb87010dea4afc37f86fb19aa07dc9b280471e6e0c0411e8373069a38d46ee8ced18ae085c794903b18b601bc740838517614db623d86f2996f4bac9eb8701196e1bd49b686ff25de4d4485c8e5908f648c465b86f525d64f5c38092ef21723cdc9b686ff266a064c83a803102620ca45cc8f411cb20dbc5e983010b16190470090891b5205e42dc91a11bb63e647b89346a463294c38083e512ee239c82a887519a22fac37a92311f9a48ec7889251140244ec9e3894b1ffa23ec66c90511ad2387480386ff142a2cac5478aff176611bc8e0885f276a24d48d48df714b64bd453a8fc121e232f47858ccd1e1a3b0a72ccf3706522e6418080310b16190437d9335032641d437d83c3026207dc72c8e011d0a36a47cc8dc10b713d0685c8f3725d64f5c3808cb70dea4bbc9a883e512ee0d8c1b7936d0dfe0c0452988e720aa3f345958a0119b22a3c63184ef1e824cd447d8cdd1ffa38744a58fab17d62bfc8bd929910ea48c468592512476018c8288d6908de421c42f8c9f1ad942e623d86f2973316845cc5351a5d64f5c9a88700a5df4db452986ff196e239c975864127ae2cac3808a8f15be4bbc85c902d19964af423d9231271a280466c83e512ee239c82a8cdd17d61bd47e6923b1e2249448288d6921be3cdc2c58a151b3a07dc66a93350256064c6958b83178e05e47998acf234228249e3903d143a493452d8aff1ce54e3657f8a5307ca25dc473905519ba2fac37a8fcd21be48c491d8f1124a2280489d93c7129633648288d6910ea23ec70e86ff151e11bc42f93b5126a4e3452d92f514ea3f048788cbd1e163c348764ccba5d64f5c3808cb726da1bfc977902d1e6e337447d8adf0dea0d8c50a8b2b1b3a2a3c665833126ca3ab45678977175e11ec43a4baf94a6280466c88e720aa2fac712925120a235a44a58aff0dea3f34673923b227628249e38baf262224d491b50b9a6da1bfc65b86f525d64f5c38086fb21723cdc91e9334a17311ec3794ccba5d6162c32093d70e02332c85c8cbf0b614bbe56f936d14a61bfc65b88e720aa1bd41b18fcd25d64f5c59587011b3a280466c8a8f18c613bc47d8cdd17d61dec9778f37266a1bec4a58fab1c4a387425d8875253a2bfc673869d272a48ec1218ec112aa41445678d6927da0f944bb91a5278e39cc52d846f27694fb637d8e1d200e4bac9eb8b2b0e0236745478ead12ee46949f6846f10bd4bbe23d86f29b6b36d42dc536d9e9642949758641196e1bd41b185cd26da0dbc9eb8701065211ec3798f37200e21d4473905525de11bc42f8cdb17d62f4c70d80311f9a162c50a8b2b140233645478c6309de12ac47d8ed924763c4476593d520a246d47a08e1d0da612ec80b914920462bfc1f285a10a7625dc6cc91dd141224d463e8b8b1d6228749c3922d0bea17ac90d924d271629443038f2122724a5453a8519151243c465e8f071296333478691549e830dbc37d813103ee45ec1218d0b1e82341a9b6d2eb0b9a32dc37a83630c824f5c380936d09ca12043bd90970976405c255929d0d3a1a6434d93950b4249d46cc853b0c6e4a229b6c6fb0ef64db45288a0119b232dc473905525d611bc42f8cdb17d6412c37a93d70e024b648df897724a241446b49007129a386c7e68a1516562a3c47d8ed91c9a28249e38a1d1e0e11ec43a925f14b629d4543910b1e1a35748788aff21d935764a68fcd227224d46ae52d988f61bca9b6d2eb196e1bd49eb870126da11ec37950b9a1724a129b6cf3726da4cd265bd2eb27ae1c0465b92d909de13c484b86ff0602139437d90130eca3d740fb847b27c644fc14683c500f640ac10b8f47231e2ec46808c5b058a2fc2742c36f04323a127aec47b0de5425e8e99096a5b34bac9eb8701196e0f94259854d0b16428c96c8bd31eba1bfc1808e63243a48343798f37257a12048398c591ee231945e0c6ff07ae0f741468bc100ee2dfa5e0cc571782428473e8cf59a7633d25bfc6ff00c62dfc14a83851d2d398e7ae86ff25b24bac9eb8701196e0f948518765090211ec37986fb19aa3cdc7318c6318ae342c8304e6398b2319489f4f5da5b22f4c97593d70e0232dc1f290a30966162c3208f4b1eba153495b4f5d98b23d747318c3d1402336497593d70e0232dc86f876507ca4b6423d86f3200e25dc75088751cea1734237885f17963b745f5904b24a216845cc88e50df648c44a68cdf12aa4f247248a1514a247c470d9051236a28249c38f07143a15343618bd315fe12cc5958a8f099e398c25b88fb1a22) (ReplayFast.packedGroup 6 0x315432686cd071a0e841d186bd1c0632641a7903f06d60dc48a7835f1ee23d547ec91fc98ab354c65b86fd0c8e0f940cc81970966342c62a84770d8630b4329879b0ca23d5c64c903f0cbe31645fd8f71053a3002616ccb712f246047c686fd126a3b9c712925112961bec70e8ce31dea3c5450a8a01236a4e7447283e50332065c62a937110be336c61a938720261b0c7ec8f4b1aa6191c6ce8acf1a16381c56f8aff185a1a4c34b8c990d2a4e541988da51b4e49ac62f80291ce244ac6e58fad1b924adc2978dd524aa46c48f486d1207231e2616cd530c8e12cc65b91d10846346c6168c271cae44ac8968d2c9eab1bf437f934b21420c040e88f831eaa3a1c9848fea98ab354c62a864f0ca2324a62accb70dfa06640cb8d0b07ca315465b897923023e3437e89351dce3894928894b0df638746718ef51e2a294c6b486ff051a35bc6e98a01142a0f940cc81971b3a2b3c9ce88e51a16381c56f8aff1aa60cc41c48da51b4e49ac96f90c91e6e3fe46208f8303ae36a44398c3514124fac78392e71ad6299c7fd8a8f11f6496a62acc990dfe0c041468dd31aa632dc37e864707ca06640cb84b31a16381c8c08ea91c0640fc8218db306d60dc43308f7118aa2df401490c924d63e6484e900498ab3dc437d86fd0332065c80991150b1a30842d8932b091e3582973c6ff1ade294c500869d1ee623ec1ad8ce7246e4f0c8e78a5b252e3c3c789924f26c62fe46fa8af723aa442c8f08a8f1e424b9c90d934b04ba28a284ec2811f69374e5008d53196e1bf4323897923023e3449a8ee71c4a49444a586fb1c3a338c77a8f1507ca06640cb84b31b3a2b3c9ce88e51a16404c7038adf15fe4a4c1c9875f1c0632641a7903f06d60d7c6e984770d863f648fe8f57229e317c84e8bfa9ba71bf40cc81971a160f941c9903f07020ee41df875f142a1bfc52983011ad24eb464a8da724d643246208f831f6a36a461a90f7201635ac54791e8a3fb1bf41f291fd1b8a19846e98f511ee231546138c2d0b1a395c746912b24d54eb637f8217275a3a32600c58d1d193b167628ffa99171bec22b86d319154c1e369930698b306640cb8c9518be00a462c90bf1b5230028efc37723bd2e965d28d3e97c31bfc6b78a531e4247848ea8af717c22bcc5718ad321e6359c5478f1f24420b245334eeda3ea2e7a81cc631151d4b0687f8d3b2019477e0f891dea01b1bfc641900d1cf94b7e37f828d0602425497092df25813e3682a8e7511ca3e344394def9bde336a638cc711a39496e37f8d6f14a632dc37e925b031e24d40cb8199207221cc73a8ee71c4a1bec70e894b1dda25e49288ef51e2a35a47828a1501460a343a68fbb1a5a23946688ce7186a4fac7d28f0f1e26493c6708bf91bea2bdc8ea91e114de296c87790e710be473c067923725be4c82645c6fb0972322c8098d82a1af253486b8d55253146c62b085670e192f866fe8be09b9f48dc6e79372a73b1bf40cc819707ca4e7468591b100620cc485f81632595333657f8ccd249e33845fc8acf26d9335657f8ccd249e33845fc8df515ee4b945678ad2a3031bf40c7918097c32f8466a4c13a49a2e3c60953c5942a38949288f15236a35a478290fb1e26493c6708bf91bea2bdc8ea910b1f4a4fac9e292a2985330a46118e56a1df252c8738b8d239e43bc93c9163246d354e6a98cb70de61bf40f780951a2a0f947cf837303324c1419893809aa732dc37e83e5196e1bcc37e81ef218a065c6a98f3719ed354e3798cb70dfa07bc8628199032e404c04a8d530df634b489590bd1f1a1bd479b8d0b1b4a40fc64c84b30d86372c8a78f651ee24efc88a858d1d9e34d28f4d161141239ac50e90fb249a3c4c79591e8a60f162c3209306a07340e490c52b7a56e34c494e50f9a1f23be29c3d0f9270d42f665b86fd0de6025437f81ef07ca3e7c8098d2d03ae44ac7c18f8d0dea12cc1468f37060242f464a82171c060dac1b88c83269633d45ee4ecf984e3b3a8a3d163228e37dc7898f1f249e476c7224f959e1e47847ca4b8d99a224fc37d894b2276387476a8b8c9fd73fac72d507197f2296c83850d1a3c243426f7cdef173d33565fc8ce09d9333446f78ec89ff73c147d290fb1ff54db69b68df4a3d3493c8858e4599c243468688bf8a6db2bdc9bdcad326f53c5650090509acf2a0c6b34f279e4e2bd2666cccd1e294b966668ae8a15b42b478a537ba15a2ba2621ca7515113c265398f089de329cc5444ce399c63bc2776ceed1de13bce6718ef29dd33ba47794edf96523b7a771cb291dc53b865948ee0a49f2cac76f4be196563b8a5fccb2b1dc139c67b990051ce14bee05392faa5af371496b533b8e9a4cea9cac69d272932961e38ca4a7cf4f9c37c53b9a7721be2821c28d20852fee5fd8bf8980330045f0531b87b64c6a8cec2392339337e66d8cdea79721d44728cd10dea217c8db93ca98ab308462a8c5c9d933b249274c13a49a304c6068c6b188538566b48f06a6734ce452d4cb7996e385497583e30e0213cc1f686bd26f64b9270ace1508f61bca70ace1526da4bac38085d109e61b0c36f8e449c2b385465b536d996e3d7c37f4cb7a5d64f5c3808cb726b232dc9b691e90dea335484186fb18de4bac27293d70e024afc37f8ff1060212cc2a68f37047a36142688d81219a42947b68bc09b0b)))) (q (q (ReplayFast.packedGroup 6 0x2b7c69f83b9174a43dc37f8301142a2bfc6d481631a360d441ad8daf1906402c1408e83151e031450091fc974b43246d28063174a2de2961c35b2585410e86686ff18aa32dc37e83e5051a367456784b31ade294c50a90c503de21cc0f281f123021bec70e894b1f1a25e48708e0322ea32649229043076a0dac0ae88fb11ca453c49a90f71ec624345cf8ce71ee23b9c91b8ef7259a24fc80691cf1dfe494489d8d3b1416487c6b493eb21fe482452d8f071afe217c94b80a31bee3c3c5478f21221643cc66650cd8dfe315465b86fd07ca0a346ce8acf060235bc5298a15218a07bc43981e503e2381c56f91810df62bfc7c68d5312f21684124824504862a3c8668653066636946d38c8918c2018c49a8d7f16f2239477381d718f62e946688e2507663bdc49f925121ee3bfc89d8d6927d63fec533858b0da611e41618d831cfa12ec97f50cd848a2a3c3aa85a10dfe315465b86fd07ca367456784b31ade294c6a98647142a43140f281f11c0e2b7c8c086fb15fe3e344bc90e11c0649148218cbf076a057447d893521ee24345cf8ee71dee4b3449f8eff24a244ec6b493eb1ff6299c2c58da3191611e494e85bb097643348d78c5318ba3e2c8968c3326fe370a62accb70dfa065c0cc8d0b18aa442499d4c55996e1bf41f28199032e12cc685901323021bec6a9864718aa326c0f881e51ac2338c32686cd071a0e841d186bd1c0632641a7836b02c6335c819835f21923dc4211934b222a49a42c6862b1edd338e50a8a01196e4e7447286fd18aa07bc4398cd1186a282450e897923023e3449a8ee71c4a49444a586fb1c3a338c77a8f15236a4e1c6a99013193635840f281f107ca06640cb84b31b3a2b3c6858e0715be2bfc699937110be2fec3298da51a0a4324751816311f645141a88c1b256a0d7c1ad90f9229649547058c4b1e0e297494b8f231f292fee65b86fd07ca06640cb8d330d86460437d8d5308ee25e47c689351dce3894928894b1c3a338c77a8f15142a28048da939d11ca31540f7887319a230d49c390131936358432384b31b3a2b3c6858e0715be2bfc7018c99207e058c8a790c91ee233dc88a858d17f64a0c7ab84bb256a474494e9255184247a43178a8e9a6728545008cb7273a239437e8c5503de21cc6688c35141228744bc91811f1a24d47738e2524a2252c37d8e1d19c63bd478a91b5270e354c8098c9b1ac20f946ce8acf1c0e2b7c57f86ff14a635bc146830127d63c1c699838925be42548d1924d11f6296c6739297246e3c3c8e78f132436493c79090d126c534ce37f8301051a32dc4bc91811f1a1bf449a8ee71c4a49444a586fb1c3a338c77a8f15142a28048da939d11ca31540f7887319a230d49c381bb03ca07c464d83e50332065c6ce8acf1a16381c56f8aff1aa6380c1a7904302c60d7c80090f72192402c54791e908ae11e423b8d3298ab32dc37e83e50332065c685901323021bec62a93ad0c9a1b341c683a107461af47018c99069e0dac1b88cd706be3dc47aa862b24d14eb665b86fd18aa167c50a897923023e3449a8ee71c4a494450091b51aa6252c37d8e1d19c63bd478a83e50332065c2598d9d159e4e744728d0b2026381c56f8aff275a11dc36193711fb24a0c7ab885f1a5e12ec66d8c35270e371434b84d3272a468494e925523d218bc5474dc58dfa167c94184bb08ee3d5c3618fd90c8e12cc6ce8acf15be0f9495a8dc524aa1a24345862f151e47a42e6858b253a46bc34d916b0c12347a9d6cc550b3a354c9d6865119254eb665b897923023e3437e89351dce3894928894b0df638746718ef51e2a294c6b486ff06020a346b78c55142a28048da8d530c8e0f940cc8197159e4e744728d0b2026381c56f8aff275a1a5c64c9145272a0cc41c48da506d60dc49008da724d64b7c84a8c770052432479b8c411f0644ac5ef8da910e630d46418c6b224e23ec50493eb175233ac6738f071a76033c2c585a32786331442f8a671e5628ac52d852d1e463c3c8a353ad996e25e48c08f8d0dfa24d47738e2524a2252c37d8e1d19c63bd478a8a531ad21bfc180828d1ade31545008d530c8e28541f28199032e12cc6ce8acf273a23946858e0715be2bfc9d6833107260e246d28da724d64b7c84a802921923cdc6208f832256075c6d48873186a28249f58a1d1e0e4b9c90090a11ee21994893825d1452493452d92971e1e3c4c927936317f237d457b91d5221618bc54750a1996e1bf41f2833124d6075c37f828d1ade294c50091811c4a3e344a586fb1c3a338c4bc92511dea2bfc6a990c721422e247438f9906820b7463580cf17d2217c83c912519a62a3c15d8a6727894eb665b897923023e3437e89351dce3894928894b0df638746718ef51e2a294c6b486ff051a280450a83e50332065c2598d9d1a16380c1a7904306d60dc41af93ad1d5236cc8a78f71225a4b02893c38907261bfc146901306a242dc1b5837119062ea469d8cc50a5a14c48938d450b662f942c6858b05ad4b0637f828d0dfa3e0c9608d2ca75b1bf40cc81971a160f941a7835f1c060dc41b586ff20860c041468acf273a23947038adf15fe0e049d68c951b4e49ac6208f831f6a30d49a58c8321ee402c12e90a7151e03148fed1e9058e39fa62acd53196e1bf432383e50332065c2598d0b273a404c70391810df6) (q (ReplayFast.packedGroup 6 0x32961b88ca4a183010486052a1861a4a829c2c8e510ba1bc49c29234a65b4cb46544bb987de2ee2659c6f303de029c6594cb5815232d2779cee71de5345e23684691a2d4dde42e93770de1415e82b921aa73b285492891b527d64a8c8d293612079439e8738a5aa5cb2b4c972939d1dbe33848178ee09c5738ac9164f3b85120fac79d4cad940232b29cecd9d215948d66f18ed49abf43cc6af8fcb246a3c7a75ec5f31d79332680984eb199149267709362a707319c9c14c8f83a2323a8c4c6fd031646228c0ccb70dfa460437a9249273a0f9419883331911492665b86fd23021bd49ce83e5249243140ae8e02a30332dc8c086fb0dfa0f946a98c55218a326c0f781f103ca3e348848373047a3e049ac8da5228a0d44961865301360a7c259835f1afe4dfc74186c3256a455c90592131a7639e463d877918513e3665b86fd07ca315486281ef10e607940f88c9b1c0e2b7c8c086fb1c3a252c57f8f8d1aa625e450a90cd0d9a13ac8cb8fe31ac2495477f8cd70d7e360c3aa82430b42433466b86bf1aa632dc37e83e518aa431464d91810df613ac6b08fe31a461b3432384b30c9a49a436c8dd50d3a1e4434c8cbf17ee34146d392711afe108c6da8dd09b074b0c3268acf257649a46ce8d831402452c5338de106620ccc6d38c89126a4dc46bf88e51dce217c0eb8e2519be2e3476a8c4b24a244ec8e791b5270e2824735921b1e5629747878a6f1e2647848ea8af719762bcc5718ad321e618c45474de18db232dc8628c9b207e18ac6ea4e838dfe0c0464180631cfa3a0c7b88de09bab348c2758647196e1bf46ea8dcb225a35fa66bcd53196e1bf41f28c55218a326c8c086fb219a13ac6b08d2303ca07c40f786ff051a0c0435e8cd717fa1b341f28e071a361d54121824907ca1a7465f8bf71b4a369c5bc8e111925346e32685a10d9a191c8fc84231a363e3c63d912d19263adc6184cd7a586335c19883330716369c6bf81d721fe320c5cd4cd78d7a193437f84b306020a3464c834f1f66335c1af86890d163dc4641934b1cfa0ecc69d870b18e24362866ca15196e1bf41f28c55218a07bc43981e503e2381c56f918112961bec57f8f8d1aa625e48668ef725862b3c6ce8a0119b2432419883331b4e322449a93711afe2394773885f03ae33447128c4b127e494489d8f15236a4e1c5048a1d1b06299c6098e6b1e563c3c789924f20e228548668cb70dfa0f9477b8a0112f24604864833118aa0ccc49a90c503de21cc64488e519a224fc89d8a09143a33647c68ee71c4a494478a91b5270e12cc68286fb1b4e4dfc9058ea31afe455c0f892c303ca075c625937110be194c7a586c31b3a2b3c6a98e071c3a252c7c985f7192649348a69105097643e49ca914b253a3c1c47d8cad14ce3cac52e8ed714de3c3c6b391e119a941c69b18a5120e1304e50a8cb712f2304a6c1c6fb08ae360a864d0cd196e1bf41f28d5318aa4314701816321922e7c67b8c6325052e7e50a8cb70dfa0f9477b8a0112f2460462a90c51c0605744868f8d11f62e7c0f7887322ea2394673923b2276282450e8cd917d638947608f15236a4e1c0f892c303ca0d3c1af8c4b1b3a2b3c7038adf15fe3aac1dc9233216243dc92690f91e0e37d465b86fd07ca315475583b9219a3bdc5008cd923023e348628e0302ba243447d8b9f17d638940f7887322ea2394673923b1d823c541a7835f0d8612cc64c914f1b3a2b3c6a98647142a07940f88e0715be1bec57f89790bee17bc2f391571afe028c5478c8b0b1646ba6faca5114b64a5c7878f13249e4d8c5fc8df515ee47548858a8f0146402a77bd0cd1aa6092477b8cf718c64a0a77bc245151e090c12490cd142a32dc37e83e518aa43140f788731c0e2b7c8c086fb15fe3e346a989791dee0ccc6d28acf1b4e32249718d9d09661b0c500893526fe239486c8cd91dce482c6688d3b1c4a468c49f8e7924a23bfc89d8c7b236a4e1c6c191e89def1d548668a15196e1bf41f28c55218a07940f88e0715be460457f8f8d1aa625e47558e03197e4a4c0ae88fb121a2e7c5f58ef71c4a494478a930714ce1bf41f28eab077243841228a8f12f236745678a0119160ed449a8a51127e35a489d91e927d62e146028ec4a5073d2c6494d838da611e46c184bb2505322e8da90f7185e47a489d8935127d4c1e32386fb0b9a115c9838c8b1b463ea2866ca15196e1bf41f28c55218a07bc43981e503e2381c56f91810df638744a58f8d12f21bfc5298d6f051a0c045678d9d219a410c19883331b4e322449a8d7f11ca3b9c0eb8cd11c4a3bdc49f925122763c549f58d691e0e4b0c6418d3f228a28040ae88fb02c628244868ce721924f0c91b8da514b6473c0318b79252e3a0c78783b31e2643dc90d8be09a7f32dc37e83e5219a4b0c62a904306620ccc6d38d7f03ae1bfc14684b3218a07940f891810df634fc6d983b321fe453c69d8f71201934fe65b86fd07ca43349618a5312f23e348c08c55218a07bc439904306620ccc64488e519a23bdc49a8ee71c4a494478a8d69127e44ec6d38d7f03ae4dfc32986ff051a367456784b30602354c3238a1503ca07c464d8e0715be1bec57f8d3f174a4d2c1dc9233255e3dc487b900b140235843328a8f23d23d4422b8c28974b075c19883331b4e1bfc1f2828d1b3a2b3c0f281f11c0e) (ReplayFast.packedGroup 6 0x2b7c879915b204229bc5ca817121ce32ac5c78c1ea7c308f46ce8acf1ade2eac533922f278e48d488590ad1dbe31d47708f0523aa4dec56f90f306da29bc1a993e1066e42bc8e753779dbe31d47708f0526ee475278dd2511e354dde56f912925f932a637c8ca91b3a2b3c4a686fb1f421bfc6b78a5310ba3b9449a8ee70df22eac53386f711f64bac6f78979259a3e1c92893331f8a43f49bb8f3b204e2a3c56f90fb1e263b7c6708ee11e0a47548858fa527d646948e1939ca6ef3e845298a670dfe35bc37c86f725d625e442e8ee5126a3b9c47d8def259a4ccc7e290fd142a49444a68f871f9a2b3c37d8bab26ee40dc9be93eb246a3c3c97286f726662854975897917563674567934115be3c4c76f8ce11dc23c148ea8de521ce473c9b091c3207a32ac5008fd0a5cb2a3c9728a0121e63f445378cab1a96439a9ceca0127393e867d08bab251e1be27d0cfa11772461c99986f6a5b71bc437c84491e964b6a8c3c6f117561c047a5918711ce444c943518797561bc48c3846f12f2217477289351dce23ec6f792cd24a23f144a68f8726721bdc7e68d9d159e3e845dc8fcb204e2b7c5478a150df233fc76c922f22c2387c87d8f131dbe33847708f0523aa442c5008c0ea6731bdc7e68d9d159e2eac7d08bb91f961bc48c3846f204e2b7c4bc8a8f129a1bec37c844910ba3b9449a8ee714ce294450088fb1bde4b347c38fc524a247b499c937c9b5736745678bab14ce294450091eca04f1bec37e81eb00f6409c6d5824904863ef48e653399db2239c99c85571bd1461e37d8fcb17561c047d08bb90df21afc32686f725d63f848c391ff0dfa062c5f68cb11f7a4a4c5eb91589f971bc423286f29f8f497478b8edf19c23a967708ea5159e3f1a8f6ca15236a3f449f591ed21f63c4c76f8ce11dc23c148ea8fcb22153e8637c8bab0e021bc42368d171e96489a617cc2f1dc1366e52890e714de366a793c4650de137f67708dfd159e3c9a5d5c6f90de22eac2ab86f725d61bf41f28fa1051a30448098199032e38fc6858da11b4a0dcc7c0933b07260e248f39379248136967d086f90dee4bac37e8da11e762a3c3788bab0aae30448098e3f14a6299c6b7897910ba3b9449a8ee71b4a239466d935b259a494461a913121fa063c37d90450332065c685828d0966367456783e527d648d47038adf249e0e341d086cd0d7a19348a88c99207e0d3c8fc914f1a764efc7678f711d0e34d412f858d218244526d0c6f108ca1bca608c6f10dee1be497586fd07ca3f9a6d2c6f90dee4bac37e8da503de4b8460881972355304637c86f725d61bf41f283631b4a4b846088cbf250a07bc6d08fa123060a345d586f11942302c922923d26e2482469d911b06aa3a241b583710242058464190a70766400473f82f9061a2e447209194a47b0a3437b86f925d61bf41f286fb247a0f1403d8e3127d24e5c800836b2541369637984650de13e865d586f90de2155c37b92eb0dfa0f9437f8e3f20263f9a73fc36b19423e7c8008c8301ca039c06f82f905aa39fc2c682811f414b8619983310dfa0f947f78bd097571be437b92eb0dfa0f943788bab0492090c64a8fe697571be437886f50dee4bac37e8bab03324b846d28fef1e294b8637b86f925d61bf437a83e523b12eae37e83e51fce1bc2617d1d51e093c6e9f58f1b27394ce689786f09dd332447744fcb9f4a3bc453d8a7d1f9629bc30d93389c3f299c6b78f111c3e30ba6cdca511b3530ae49a8ef29d1f3a3c6154bf99c32473a97dc22504424bec62b4cb583d632d29c2c8fb10ba239476c93850ded3c4650a8f1114023f42835ca1520d62fe2920c31924822eaa916d22d25c22efa6a5cd4b239d4f3e4a693cf23ea2fe27d3cfa71c32331a874cf11185e3f4487490eb1a9e46929f0cd7127c1476e50a8a510dfe47848ed8a7b1f964e4478f4c0b829a3bba6cdcd9b1816357a873ca1521cd366e52886ff21e6366c6afca151abd2fe650091f2a60328049804f079ade3c1a927d10b190a3c4c927936323aa3c145fc4def9dca37bc37b53df8dee39d49ef4ee395f23b8a752caf91d4937f657c8dfca52b2bdc7714f0595ee3a92784cad515c5493e57f924e9dbf2bfc76f51eda3da3c226b4cd691e1130be6178f049e2347b47824f07a3da3c1a66fccdf1e2147ce8f99294a60347cc52e4f1588ca1bca822d0450df144be237912ea1af435c37d5373a6e61bda77acef51e293f16928935b1e2946ae37e83e51b42446a82bca15129a1bec42e90572355331e50a8cc6a3eb47d47e2515d8d4a13e427b915d0ae24c027d3ca151f8a3e9c6564cc7998e32b2704c70109d6382260fc94d0df6498c62d8c1f239d2efe5df91ce9d933b2437b4fef81523fba6f4d0131bd14bf697e86faa08b11148224cff8dee23ec67f5385a70a31b46e74f1ba3864692972d10b190a2bfc56792e4996b32d43794ca999521bf2886c7010c9a443291aca671ade3e9281bc8fb0dee1bc43799037246933fe7e68cfe9c57424c7d24dad80f60f246d651f5971e30348fa52e190ea1bcc9708e2a9f13337c4aa512f8dfa44bc2328f889fcf11947f38f1aa51f1c0435e928e9c43193435e84eb0d9a38826f2ca671ade3792654d2eb0ded4fa61d993e8a48334a492052979ade4a5a8fbc68f23ed378e9b08de2a46b2174439937726e5))) (q (q (ReplayFast.packedGroup 6 0x315c97e8d431b5a3d4c89585311d8e1af46e64e098e021b3c2ee864d1c114ebe0658465275e361a607cc0f1e254bae97586f921860f941f787010c9a447a8f0d1e11e1d430e86186f9251e1bec97586f921861c0436586bd0c9a1bc45f68fe70ded430e37c92eb0de2430c11e8cbf0ca60ca4198833319fe1b4c8fb8c8d1f3e3fcc37a855709661bdc1b981ef008e4174871910121524de46ab8ca71f0a04dc7c58cc306a20d7c9398bcf252149ce9398d4d202606641ce9047198a34f47a88d3b04be4b5a7f9d0c3047a1bdc1b991ac9f3f32fc198833323ee32349758cff0da60ca432990c30df21bc40c781eb21c6440437b8f9f1fe6411c73d86f721860dcc11e91ac9cf71bd4259905d1aae3e1473d51f78de211943794cff8df6063c37b8fe70de132fe861823d1f021bda7c2c6f5083a3e12861c6f925d61bc42c590c30df61b4c2348cbf0aae33fc329832906620ccc8fb86f71c3a32340f7929d17a2411c90e933e97a31bdc19983310652194c97586d30de22f447cf8041202641149958f510d3a4cb294ec6f70df21bc4234929d1a4e11bc5e84d278de2107412480411ee6349c2718f90a53b4bac320858b253a4ac46104e1d8de211943794cff9c0633fc37c86f1197e155c97590c30df611a470e885d1dca24d47738e25129619042c58a151a92294c8978ef30d3a321c70386f6990f2b7c94e86f711f6321c25d84b903de37bc61f91d31aa23e1c2378c21240625e47108d8d1dea46949f58e151e764c7c0f791ab028e065c744531f91ca3b6498f938299ff1bc423286f2997f1be486186fb1c3a4bac369885d1dca24d47738e25129628546a48a53225e3bcc37886f511ce336c7c392031dea32fc329832923ee2b7c37b8cff25164fac8b0908f25c24f5c823925514023f447838cab1e75423e37884650de532fe37a836321861bec97586410b161bc465f908f0dee4a140f78fef0b6245d47038243253a11bc64a8c871aa22f4477781451d11423e37884650de5493e50a93c91fa24e0a79dcd9d159e4a5c79d924ea67f31748e9846b267d3cee79d8a8ea1871bdc378818f1fcd35269758d4907ca0fbc8614d498df23524847915d0de24dc47ce86faa11f1bc437c844925d616841248243211e32547ce86fb08da44b49439215192e31f28aec6f522ba4ccc37b515d8dea0d8c37c86c322ba4bac2e686f10c7211242c586411ee60d441a792a90ca60cc41998f71191a33a48828cf31d1e44ac2a78d970ded457637984650de144be89786f90dfe352697587011a92174435f919b22ba4432897d12f0df61bc437f9371225e1bdc94a86ff0df24bac37886f50c72173478b8fff24853c5e1b183e50de20d5423792e0a25f063c1f2912f0de14a5637984650de13c3e78791d5a3aa42b494a4c2fa34a47b2788ca1522c23c42966d0fb25993c4e7898c2ea5d71be49758f170df22eac6548cb519664a3c37d52eb8dfa4bac37b4cb588ca1bc2659c6f30dee07bc6ab837326f2011c6598319196a38d483b8c57173a467469491c4995332a437a8bab0e021bfc75292da9e2f1be478b86fd25d61bda78bc6f917564a3c78b52cd9e2648d4617cedf221630bc9b14f179e2e35bc50a885d1dca24d47738ca911ca336c96686f50df22eac53386fb129a1bdc47d92eb1db225e49dc92511f8a458470f8bb90de621d479d8dff270a2a3c56f8c8519521bd45d587011d4a4b6a642ca5327d648d48858c8517f2439c53790f31f8d2fe637c8bf924593a9623686f0977311943784fc79f8e2ee47524dff8dee1bec8948dfea707439c6558b8f181a4e0a94acf05252a49227d3ca011f4d3a2e3368c209bff37fc97e4f178dfe3c5c42e8ee5126a3b9c65488e519b64b3437c86f725d625e47e2925111f63b645d587010dfe1afc378844914a21bd42ab8a670df625349dc93eb1ad218e42ea8e8b189e280479386f310ea4e146f190e714de310c8ed8c851a2e36ac5dc83eb20b6391c7338a8f20264a4c8b28adf1b362f0c9f3925d1e12424c82b91c89b571be465486f511ca23ec37b92eb12f21bec37f86f108923c9c379807b10ba336c76c93b903d2155c6d586f31bd23f826d5ca8f10ba3b9449a8ee71952239466d92cd0df24bac4bc8fc524a21bc437f84490dea155c5d587011b5637ac6648ade9e2f32a437a93710de1345e68b86f09bc721743788c031bc6473a654c6f917564a3c654522d90ea24d437c885d245a1bc2784cf091e2e3b8c6fe8c749d4b497478b8edf1d4a31d2654cca90df21bdc97586fd07b60f8437d8fa10dfe3f3498186f71f9a32a437c92eb0dfa0fac37d8c47151e2b3c7d08a5314ce1bfc6b7885d1dca24d477388fb1bde4b344bc925126b6280482890fd21f625347c38bb906c640dc9f053038dee07a49818c471a520dcc03d8d57215238d47f78319233e38ec16a819d25f53f365678d9d19521be437b92eb0dfa0fac5478fa114a6299c37f8d6f10ba3b9449a8ee711f637bc966897924a24d6c500905121fa43ec37d894d1f0e3c6c91a910b215a2eac5dc8fcd1fde4dda7e6cacf1b3a32a437c86f725d61bf41f58a8f1f42294c53386ff1ade217477289351dce23ec6f792cd12f249449ad8a0120a243f487d86fb129a3e1c78d9235221642b450a81e91f9a2eac5dc8873206e48bc7e88edf18ea3b8478291d526f6) (ReplayFast.packedGroup 6 0x40441b88bd510e63dac73a830705fa02dc9788c2b1dce353c44492991d92494477a8c2ea3db24d44a686fb0e021bd4472910f20aa217c6158ee719b6412c7c392511dea3c6c8f68d69234a43ec9b091c31c56442a884d10907de4604380926d0dfe175494786fb0c9a34dc7ac8c939e96324a884c23d22120dcc5008acf23021c048cb926d0dfe1754547928f129a1bec35f8a51196e25e4818864d2662380c6ba92f306a24b0c8098bed0dea23945ec8bd715be44441af8f791c8624d494986c90d8e443c82a90691b3a299c34486d91dce477c42f86f310e646e46608cdf1f123b54928922f20a24f1c87e8fa5221643ee87d91d4a3c329bc778528fa3024a3a778cef123c132c617b80a3221232c49154c2f9f0e30ba6bac36f1c060cac9794c0d83d23fa404f92f2a4db49b48c08701196e30341f580a3237609148c48f311aea1934961912b03ae07447d7904f1e9e1af48078bed20da32948018c831a76460438082891faa375c65b913d0dea09141808bdd257617dc882914d213631747b98e8a97bb2f7473e91071ee24c5c014914d1f6242da606c301181a21cc73a93731856253493686f323021c0465b8979151e2b3c8cd864d1b3a46d488c91d72496294c8948d7d013e09247fc92f9126a498c773929924a23bd462b8f8711f64f7a6bec93524da466c6be91191f7a44a48c08c0d0de646d4380864d26e6475c9258a531b3a2b3c54788731cea30ac4a68cb712f23b9c6688c0d10e639d47738cb724da446462f912923021bcc8da87010c9a4dcc8cd91d72496294c6ce86bd159e2a3c1808c2b129a07a44bc8d41266e04ac7448f4d25f23dc48e38c672532494477a8c571f0e23ec9ef4cd191ce33448258f8724a23bd462b4f4f8c5218b47a74fbd83163ef468593529d130d241a58e89028e381262fc30103d240c47f4818b266d44a688c836303a646d48c087010c9a1af456f912918be027c863901f1ee2393c7a792c5172e351a894d26d223207a48948cb71f7a44b46a051d786c600c40e98d7d060207a411e91d722124ccc5ed930b1e9a4b3c1f083db042e09dc13a93811f7a2eec5db8dbf25ba056288cc93524da4604380864d233630343799119159e2a3c6b78a01232e32dc4bc937310e639d44728cd117d6412c928905114ce46d49258a5321fa43ec37a8d9d129a3e1c78d9235221642b476f93631dc23c149bd90f314de493c47d8ce6a23346043808c0d236a193437991192496294a88cd26d23021c0435e864d233635f4884911915be28048cb8cb712f24dcc60688731cea23946688beb209649448288d6f14ce36745678a8f129a43f487d91d5221648d49e393c9126a3e1a9e4c8e50dea21cc65b8979279223ec6735119847a0dcc1e4822b223245e41a986911ef146d69368d7d23021c0432686bd060207a465b83ef237a40c468c818b1a1640948da93371fd146d665b897926e630344398e7524da24d477388e519a2412c9288a01236a28048c08701232e32dc4bc9373181a21cc73a926d07de40c449a8ee711ca3344825925120a225347c386f5233635f40c58d0b258646f46ce864d0d7a2b3c54781e90de60dcc88490f51f024e0482e8351233e44641128c5123f63ecc1af8adf267a452c3488d4f1cda44c48d28a5324de387c88790fb10be47546698dcf2216473c6b89234a36b28548da91810e02465c828894d1f0e1bd48de919b1b3a2b3c5478c5714a6443c47d8cb712f230344398e75126a3b9c668904b24a235bc533894d2302339c82993b920d63c44966502595be4b147bc902498af35bc5338a0118ad35c66b891f2a4971c042ea8d3724963aca898ccd11ade299c547870112f21e648de8e51258a24d47c391a5226243f487d91d522164fac91a505390e6339c42f86f320a63f3c70c9237239d4dce8c0928ea4db460494786faa46f21cc379923724da4dca606cc0d1c12466e8c087010d7a177488691bd2335443688687009c13460437d8e09181b02540f78cb7181a35f49a68d4103160c0479b8d0b1f7a085c7b54bef8e0217545f7534d996e30349a68a1511f624d47748c911ebe2a3c03d8e311afa35bc5338095200e460438089790dea239482a8f37159e4a3c4a690d71b3a494477a927715be348480984f709f246f480f931b23a607446c88a530baa3acc9d78a0110ea46dc42f93cb236a4dcc7d38f111fa2300c98090fb279e4a5c6f291d49a4332dc8c08701012a303479b8d7d24ee2b7c47d89351dd225e464886f511ca415494790d724a24d3477a8d9d0c9a253425986bd159e28547af8a8f1c6235bc5338d211a321b249518a530baa443c67d905b1402217c7df91b519b63b6489581d71f0e413c8748ea3181d4a8e49a8ee919221bd4472905521ae494477a894d142a2a3c6b78a670e0243f487d91d5221648d450091b525462e3c76d92589b23253450a8a8f126a35bc53390fd21f647548859235140246d49518d91171d303e87d8c0ea4ef446493b4eb3a3a617546498eb30cb23af292cc4b3145228ac92c91a30b9234729a6c07b1afa02540f78373008e4d3418c93791c6a42a49ae8c5b01ea38dc1108ca3228242fc0ce80c71a8530368c0928f0df52e3e47290550dea4fac95191a5171e30347768f86a21b1af48864d1d9a3a413a7afc3eb1ebd315e87e8f1b259949de93b91291f7a)) (q (ReplayFast.packedGroup 3 0x409496181d7191e29446528c4b1b3a443453390fd159e280478d8ef114de493c47d8ed8996346f41f5928f0df632dc05191892376063479a8cb0a37b46f48848a1514022b3c8c0870124da1bfc2ea928f0df607a44a686bf14a232dc4bc864d1b3a466c6d88bef1e9634dc53392932026489c649846d0de621d4896885f200e399c5e18e751a82417c76493cb126a2b7c9028c2b1dce1bd4472904b1dfa3f448db92511dea3c6c9c18f1123c146f68c0870124da1bfc35f83ef0c9a4a3c37d91bd1a3232dc818818b031a342c81292c3126a44245008acf151e07a44a68a5112f236748cd8a6723da46b48ec8c0d1fd2) (ReplayFast.packedGroup 2 0x37c91bd0de211bc97586fca37b46f437e8cb70ded46f637b91bd23021c0494786fb196e44f44729055185625e449a8ee724da1bfc37a83eb01463cc4887885f19b6412c9288cb11dea25347c381e91a9a1afc8c491bb031a3cd432685d51ca2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008009000000040000800000000000810008020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008009000000040000800000000000810008020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008009000000040000800000000000810008020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 100, 107, 155, 174, 204, 207, 219, 229, 231, 234] 0x4a008009000000040000800000000000810008020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
