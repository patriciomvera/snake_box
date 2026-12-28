import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12789e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4346)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1111a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1328b4)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeddd4254)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x420740c815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x117e2844e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdcdb224a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10d613424)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4f01e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf55e3258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11562326a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf15db256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbbd702de)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a844)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe9dcc252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11be3026e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x6b056)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12e82c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x13c848)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfe5f525e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c151) (leaf 0xe35bf24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb8d6a236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x121e3c272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x19626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd0d9a244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1035ff3fc)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x1378be)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12681c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615428)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1d239c64869)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121892)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x10a16f) (leaf 0x116e2626c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x85)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12c8a8)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xbdd742e6)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643484)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12a824)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b448831) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12f82e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3545a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738e3)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdd5b324a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10de14426)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x3a43c86d0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10716f) (leaf 0x13683c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12589a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf25dd256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x124e42274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1171a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xeadce252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x138840)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12be50278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 31 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xc9d8c240)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2444788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x105169) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122e3e272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd1d9c244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdedb624c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x101dfc260)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe65c5388)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11762744c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11518f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b124a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ce12422)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf45e1258)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x125e44486)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10760740c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x10e1b1) (leaf 0x63e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12de54278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe25bd24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x15229c52889) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee5d5254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x102dfe260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10de14266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xffdf825e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x115623444)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12581a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a8c4)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea5cd252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb355f2bc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11c63126e)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x73066)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13c8c8)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf625e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x114621440)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x109e0c416)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb956b236)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12263d272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd159b244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb155b2b4)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12689c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf85e925a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e88c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12964b276)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c54869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcd593242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11762726c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11218f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdbdb035e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x7)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf3de0258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125e44274)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x107607262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x12d653278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x10615f) (leaf 0x12f8ae)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x106151) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12163b272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1035ff260)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x111197) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x13783e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5a034)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x128649276)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x1111d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1368bc)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181ed)) (.fork (leaf 0x10d18f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c2884f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1338b6)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbd5732e4)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x125643274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeb5cf252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x109147) (leaf 0xca58d240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 7 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe95cb252)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11b62f26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6a054)) (.fork (leaf 0x1be2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf95eb25a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728e3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b1360)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45282d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10d613266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf4de2258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126645274)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd5da4246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x620bc1682b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x132834)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xed5d3254)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13d84a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbe3888184865b19b44174095812a23a425188f0863f238c2fa831e865718c4351432991be1e1c26284e0863f238c21d88490acd0226044848f11dd0c7647a889711090c660d785250a3d0c4e3a5898f0e910c2e39589990e5906360c688e48613002443488af11a90c1e47386d30daa162c2c98891111e24042e683058b960bba17fc6c7131a1b2a179c89711360a8a178c7d10fa60612177c6d70da206a2174c68310c21b0a172c4e511bd0b2e3cc879f12010b161f288c311d10ace3a982b2857f0b9c16882bd852e0a640c142bb82a61cc4159c75703510abe27488de855b043408781868527229444b83ca851f1bd437c818482a723bc39681530e610a2e147828b0305038604280e084eb0a54149818284df09bc13a8186853b35b46be4217842e2f3a144c21717990a1e10b8bca850b085c5e441cb83962b8a141c1cb15c10a060e58ade84ff072c56e427d83962b6a0edc1db15a909ce0ed8ad284e3076c568426d83b62b3a134c1db1599078e0f18ab684cf078c55a426383c62aca12fc1e3156109760f18aae84b7002c553425783fe293a128c1ff149909360ff8a4a849707fc524424983d228b20f7c1ef1439091e0f78a1a83e307c4507420783e228320eec9ff040e07744f84245840e27b2121c8dd0a7d08fe46e8454845b23cc45982258ca61fda10fc6f711e1087617082d0807700ec0c1421b835a120437f8476843304144704217978600045e24215957214c455d42138b7a16fc2e085c303521bbc3788900831306244724211810a0202107c7d50fae0612102c8e30ada25ac2b541f7944a289c0f6c48d11cd07ae25088f083c72aac0d78aac83b72b24565814791ca051c474853d11e5076655c893b1575072e56b81b715b1071e26388ea81df2a5c54a8a69126a29aa04fca7f01de2a02005c00b152229fc54080f9001607f40ff8a91013e28fc5278a61001607fc0f48a91013e2a4c53b8a7914d229ac52e8a4d041e28f207cca531266295204fca8114fe28d44948a368017084404f81ff14a207f452181f7146607bc51180f9039607640ed81e3038e002c6bd8d791365002e00589c0838f071c4e741e383d627620edc1e313cd07660ed89f68397072c50340f983da285204fc1ff03fa07a40f781f114ca299c5298a55149e28fc5208a35146e28bc50e8a0f01f207740ec89ef13e227ac4ef809f13b903e64ff89f913f603e4102421183fe07f40f48a7b14fa29a4535820d14c2293c520820f945a28944928a26841b29ac5348a53125e2952103c20713b606ac4ee420783b2277a102c4f511c107fe52281b3148d07f60f481f7146107a60fe81ff03d207740ec8a01140627ec4f789f113d6277c04e89dc83ff07c450841fd83de287a0fbc1f703e207b450941f783de28820f8ca090006282a0f7ca17035a28620f6c1cb03d228120e5c1db039627d20edc1e303b627920f1c1eb03c6275a0f5c1eb03da35e46bb89b083db002c4df41eb838e27320f4c1cb03ba27ca0e5c1db0396278a0edc1e303b627520f1c1e303d235dc6ba89ae83d3002c4de41e3838e272a0eec1cb03b227820e5c1db0396274a0edc1db03ba35d46b989ac83bb002c4dd41db838e27220ecc1cb13a207640ed8d711ade26a20edc00b136d07660e389c48397072c0ec8d731ae226aa0ecc00b1371072e4e381c791b6270a005c8d7136900260048969001507160048967001507060048965001506fe0048963001506e6004895f0015001e0048949001500160028911000d06de002890f000d06ce002890d000d000e002890b000d00060008909000506be0008907000506b60008905000506ae0008903000506a646e88d911f9061e46d88d711f5061646c88dd11f1060e46b88db11ed05ce43a800a82e321cc005416f90e2002a0b5c86f0015056e436800a82b31edc00541578cc6001a0aac661000d054e32e800682a3196c003414f8cb2001a0a6c657000d052e31380028293188c00141438c32002a0a0c617001504de2aa8006826b154400341318a9e001a097c54d000d04b62a580068257152400341218a8e001a08fc545000d046e2a180068233146c00140ff8972001a07ec4b7000d03ee25a800681ef12c400340f5895e001a079c4ad000d03c6255800681d712a400340d788e6000a06ac46f000d03162368006815f11ac00340ad88d2001a055c467000d02a62328006814f118c00340a588c2001a051c45f000d02862138002813f1094001409d8846000a04dc0070842001204cc007083e001204bc007083a0012046c00708360012045c0070832001203fc007082e001203ec003082a000203dc0030826000203bc0030822000203ac003081e0002039c003081a0002038c00308160002037c405001101b61f7800880d70e7c0044069843a0012033c217000901660f8800080ab07ac004405382b20012028c157000901260a98004807f0544002403d829a001201dc131000100e60978000806b02b4002403381520012018c0a5000900be0518004805b01fc000402b80de0012014c0690009009e0338004804b00d4000402380620002010c02f0001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa9447742a7854e23ba155c2ab11dd0aa615488ee874706b404040df81be237a074c0e911bd038e07188de81cf039c46f4037835600da0c7c18f11c906fe0df83a28317062c472417f82fe238a0bcc17911c501e6001807882eb05d4471417b82f6238a0bec17d11c514060d7851e8387070c47444ed8ada238a274c56711c5139e0e288ce89cb1d0c47844dd910e23d2263c88b11e912f600488d48973220c47a44b78bc623aa25ac58b11cd129644488f48883221447a410382062382080c10111c10f161e288f486270c4c4784263835a11da126c5e511d507c62ef88ea81f3176c475404f809e110447140b784c602dc54f8aa1152e2a5407780f9016e2a7c0778a95152e2a842868a81150a29bc0f88a53038e295207cc8df022a29fc5428a6f03e2294c05e8a54816f12941268a8114fe03e41268a7f096a129405b81f114e2295c125846103ee091c1038471048a27a448b89ea896b093453f84a511be29ac53780b703e103e65348a6f01f207c205bca53016e2952203cc85080e321a259c5dd11d512c6473848b112e14c42c5417782ee238a119c2330472060a05fc0c1017e060a257c8df0bde122c17244ad91ca059c0a2818889570c440c14107820e2382254c833132620aa238c47113f909361268a88871b0e346a044a7871a34fa252c24d151507de0fb8a2888c3118451c442b905620bc1f886950855128e47385c10b1d128668d88631a3909de61b8277187112665b585c516d9123e47385bf0a56164a246cc850eb2321a241c005030d11d65d481e7174d11ce5bc8b7b16d62db45af894716ad115e61b86d91871114e2d888e8856b0b3c49682d884b717b42ee425190d623ca032c06508a62382124c2ef08ae06a20c8c19111c90836448888f120107fe16a8951059d07f63aa8751120107a61c4816106d9079e47581e903ce23920f4c60d11c1078e05580c50d41076e15a875911dd0766186836f0661072e0d5842a81db239c2c989850b1d030e294858a813f23a429c85bf0b65002e0ec84730396076c0f78ac703c60944124800b03d207f40ff8aa7152a2aa4529820d013e29545298a97152a289451380c309ae237a04fca2d1482027c52a8a53152e2a5451a8a3701da13b4470409f949e28f45268a6314ee027c54642498492297412d80ef14e5094612d80ef04a229dc547800b155111ce5728aee83b32c0c580847315e20764579447383de2b0c139828304cf2b9457641ef84ce11cc1268a8f03de094453c4473954a09345448a7f15022a8c54b8937152909360f78a7514e608340f8c1dd14b107be0ee824914bd0776126847308ea07bc0f8847103b911d60fb8a2a88e7118451d447188e223844fc845313f511c64fc806513f5001e5da8007176d11be5f8800517e511b65ff867118010eae1d588e119620c0c65943ab99620eac65943db9a22212c689438d871a34f41ed8d3a871b0e3447a446b9aba07146af42579aca00246b342518492298c12b846103fa28fa124c25108d607dc124446b88c228f20fbca2511ce289c0fb808911bd11a64788be30caa2f92233c8e7112a1196297858a88c723940cd80570319118651a8095146d117e54a8a9708bb145428981a888b306cc0c344578c6e1aaa22ac5c10b7e0bba225c001044e112a226c47d0902120c46f88ef07b20b8c0fd82a2889707e40f944499066265c41644479032200219fccf5067e33da0dec147012a16bc0de44458cda21044184443885e17341ba443d8e5623ba21ac58911cd10be2e785d305dd10b647a88831336222a1e4c3c911e910a647a88b30f92220a213c7c30f8a0612212c56911c5108e28481a8884317bc2f685f311be238c02680e2883f194c3a6441d89ce237a20dc67b0d02061220cc0b511c1019603288e4882f0eac47044158e5a23ba209ccf5101a33da208c8410ce620b20e8cb6b03a22db2207c5170a322402206c47f09c10cbe389832e881722cc479438d9a7634f41c6889911dd10262fa85dc880f1da43b181a8880b24f40c7440386f2220a1ffc74711e10fc63e687cb03090fbe58f8b3287db1e943bb43eb892616d21f3c8f30a760f9a084c10911c103de46f80fb01ee137a1f4c34511fd0f9e47988b505e20f963fd898d0ffd0f8e3b0890087c334940df8d2687af0c341e643d399ea33dc40c881b03510e4e478865311660e4a1e5c8e10217078408543c7821623821e0c5f511d50ef60d486370e6904164708927020907ae1698959059d025604a81eb11c10eee62d8c6e837332f40dc8cbe875b351c1d643b78b7223a21dac30d07890d3635286d106ee0d321c3c3871aa10eb61c38d4e87230e4447743ab8f5e23c21d2c8af114e24021d0c3d907990e7e3fe88f2873b238c2fa8398873722bc30588d48733238c2b4812d0acd0e5e25e8476872b1e5c3c382d087270de43a14391854e2534154438f83520bbc334862b0d4d0e3669d83df1a790e2e3b28900870f352c0e08d4c870b2124336882e86f31c341bc436786ce237a1c0c8f30f9208b21b0c78706c10dfe08c856686f31c2c0c24193832623921bbc0fb025e06a21bac6d30daa24021b3c4e112fa137a19bc335129a0cda1b0c78f0f2e23bc14682d086af23c43a5899d0e8907265b581c916d90d4636289910d850d3647185650d4a04d4177434b8bc623aa15dc2bb11dd)) (q (ReplayFast.packedGroup 6 0x197e318853e8cbb08dc11881828cb71b1c4c586c88cb3113c363465798c2319a32acbd104122f4a17acca505ea329a325cbd10c7e2f4a290c5210a01178e2de864a824f23a42df85e282472a5c54a8123024e061a325c5c31201191e63e8c8e8107020c1d1464585fa2382321c1ad0305190603085ce8c7723c4323851702aa1b3231ac2ef0352191c366462f85c60b42056c4e9015a13b2316c83d108e2402315cced19f918a617e82b48c4f194c43086cc8c4b076c0c3462388ea0eac1c384a704ce0eb4141426b84c209ac15a46218b8206a230fc2d512a60b4230ec6a513121a9a30dc48104c518662e084970a89185e23e826281ab10e435280d508490ef647782bb056612241de4615886e142420e4613856606a431b851c8c230dc40f4460f91de18f445184148c1b126c131460991be1e3c21d88df091617dc27045f991de06a415984890a390f7e45283df11dd124e24988e8817702e405d818284a309441c486c28bcb069c0d285ae8bc714e42a7417190ca12f20b5c16b02e220ba2f0c83b106905fe4718179127205fa2efc4310395058e0b1818287cb0f9447945dd8f9e23ca2edc8df090e141c172450583520bbc32486cc81ff23bc244854b01fe1412249c4930b8217661db89870a89175e0b0840911c507b60f688de8ba7079c294440591ca10140c644ab861e12aa2e7c0410176057c01b45cd827a05f22e5c3c30b93069c0d281828b8f079c07c45b98c0617a429445b783ae14a2281c1450a0516d60ba893f02ed16ce0cb819b030d112642484488087010c0b480368b63132413142f585ea1e4447745af847608f40c145ad8f8e193429f40e991be03a449180e28b57335c6744281999a32a414045a9991232622d1cc6318f516866318c768b3b30f4629459b9826309a123cc131859085e12382168b332dc45c2459788c22d6a2adcb4516b515065a28b6087cf0f9c599425d84ba2c42238caf7162111be12e8b0a88db2bdc585446b88d211c45b9446988c211bc5ae446188c211b45a3446187ce11ac59a43e784fa11a4590427d84ba09f45864211835a004413a821084bb09a412e8af884b723ac0b0825b11c50e5e386847d035a126c1cb43e180ee01cc1f341c58bf207143c688531142233a1edc8c50a8107760ee855a840f0774542820708c22a72134c1dd04d20f84543438d87b60e322abc3db0aad11d623a85568b2733cc681459199e2340a2c7ccf31a0116366788d008b17334c671458999a633822bfcca1050d15f66418c948af7320464a45779906324a2bacc81192515c662d8c708adf30cc624456d986a31222b5cc35189515a613f8c1e800f2e4400345679726001a2b2cb6916f9158e5b38b7c8ac32da45bf455f96762d42005c00b165915760058b2a8ab72a1413441dd8ab6077452d455b94ae29c212bcd5504ad0a0e6a9825684e735546ac42679aa6356205bc0b71629091605b8b12801702dc0058b1683df091457d40b78ab6099c1418273016e07bc562455b848a2bfa2acc24515f9095e6ab8256870f35241c3438d9a720e322abcd370719129e69984a687b7343c1ed44759a1a0f6a144cd0b05110eae6848288850f32bc1434285995a0a120dcccab03720eac65b41b98372330a13fcbe104fd09c65ef827084db2f6c136421797ae085a003cba5000d097e5d1825e84972e7c12542479736091a238cb5908df2d0c236cb3108d72c74234cb0904fb097457a42699536081a12ec46108d209f41348abd15320972234cae515cd118654183e194ae29b20fbc9eb03ed0a764f481f684af0a7412b846b1ac5095e12b8d6a853b0a741f0846b1ac10f8612b8d6887b70f8469183db1a310f861f08d2c85130a2469083db1a2d0a261f08d2a850f0a1c1d58cba850f06e46634285850a0eac65c428583723312140c281075632d2140c1b9198109fe13f828108d22fba140c46f17f909fe2368c0a84e309c413f846917d909fe2378bfa84e311b4604426d84da09c42348bea84e311bc5fc426d88da301a10bc21704da11a45f4426d88de2fda10bc46d1809001e10b800708ea2eca003c0071781097e144825f08ea2ec212fc007177d092e143824b08ea2eba125c0071779091e142824708ea2eb2123c007177509161228281016e2b04138424595ca2baa103c20704fe09b412f8abe840f2b9457441f7849611840fb8247040e0914238447b8f5623c21a6c0fb069904ce0d78167028a04ca223c8f30c92111a23bc0010cf2193c3144417835a11ec23b432d90920cb2181c5570606105a2abc76b05a9113614b844c810306b4058809301010f5e47a83d907ad15563ce87ab0f52106416b400980122352206c8df098210321cdc0090735154e1fe882e8437134410d455191ce164c4bb859086ff0dfc4714105820a04221e1c3c311e90f361e688f48a9f16dc474454d8b6623a22a5c58f11cd15262c688e68a8f164c47345458b6a23a22a1c56f11c50a8e15188ee8a7f0004314453d8ff223ca29ac80111e507060e088c88a671fdc479452d8ffe23ca200c1c50801039607288de89c3138446f44df89be237a271c4e311bd14a62f088ea8a3f177447544bb836612ea28ec73311dd146e3a588f08a331d1447845178e9a23c2184c7a30611090e0a3824283e700040f945058e6223ba281c1af02650a8615088ee854b) (ReplayFast.packedGroup 6 0x162635f88e3035600dc0c2804f0d750a1e143858a84db0a1c2c4424b849609b2122c245164d02de05b8b288b171c9c2c5427f8e4e337a138c2710c9609fc61045ff84e230722fdc27118350a1664f828483af17ec47385ff03ae237a2fdc8e30bf6239a3bfc0770efd1e8e03e87d50afd03fe07f88e68e371e3c3ef4225844a23ca2e6c5cd11c5017e059805e8cc319a438d45b98ce619822d8c5b911d516b638585ac890312042d84043845e010a1d0c7c911ea1f3c1d04211801a08420e3c07d038d1c2602e87a289971c24265474186921d0238cc71911c900263d3800888e31564238410791c2024408346ad90921ab23f1c89709491f7e24587de8fc310dc35447df8c7a228c39b47dd8a4a12d23edc65311e51f1e45988f28f7f3274142431d91ea1f5c18e47bd80c200da35cc6b911e91ede424843b0d451ae637b88970d711ed635681a88f6711441f844e79142139a3d7c1c703091eae18a831703051dae240876a85b70bf416d41c780ee01cc18c40bd817a071c46f410991c2041c48d810885eb0bd42c447a38166057c35f479f882623ca091c12311e21234477472991c2041c48e83c68573322c0dcc729193606e2091cc850572321a08bc01f003a2a5c54a8123022e237c28688e08f331814470479387a623ca2d4cc3712ae30e2140c5a905011e4626984d107e11e363e6882a85d3194c174478985c223ba3c2c8eb01f225fc25b4783822a144c46f43df87be239a30bc49d0c2d0896430822481cb039446f477f851e186a3bcc8e916aa12643b7cb5f16e91bfe471843b0dfd1a1e46f8a6b0d0d074667e83aa839307440e488fe891f239c2fb848e8e0b1c1438481848ed71c2424e826288e72dec2398b5516bd0fa667a8cf7067e0fa239acb6b0ba22db2298c2f10e6904fe09f853111c51d9605880b303051d061a388f3030e20643a04763991e33f464e8ced050a1d863938cdc8eb31f8c25a475589a613440c2475391de08041524103820224ac081413b91ce04e409d88e30bda12d23a6c79d09c91d2e45b888c854b23bc155892305491d2620488ea8e8f1d1c47544538c0a114a0f6c5ef09161382044c08903d91d1e2f6851e8e8b225c4464743916a22323a0c00303511cf6328853e8cc7015c38c418f91ca063c48d81908be7212441b441f8f3a107a26ac5ef09aa198c2f9473591662232331c4c5099e198c46f45f391be17b42f988e3008e038a399c8e3027e05ea017c219005e0402398cc4108ad1cbe17182910c3d132e265860c8a0f22d425c44238a0e108a396c111022623fa395c069030d0ed647a83d907691a1e07782690dba29fa145c28b0c5d188e3c58795120115fe10486e90a7d0a7647584c50965085614e868683df085458388e511c62bcc0cf81ef161e2c8a250c29d0c450bd617a857e8503128417a828083730bd40dc4559842a156210bc64b042d09b6325826c84e3192c13845698c9615a2122c2150489097610a81ee83ef07dc10a825c816f085405b4597842a07dc2cb4469842a07dc234446f83ee0854237446b83ee08542358b8487cf08540fb83e684fb08540fb827c84d308540fb826881df08540fb80ee88c308540fb846116c1157e005855e88eb0a7423a438d853a0e322abc29d0aad0a2614e828887570a741d5458b8942162a2c4c4a10b110a1617a8284850f0bd465182868e531284667472789423342392c4c10986061231fc79509cd082631f820911dd1c8e26084c3041d1c8647781850e0618c420a471f88e62cfc5a445d18baa17440d4471d86d63412073c8e70b8203b2072c0e71226039238dc64f0cbd1c0e38087030309019e03381868e33062c4a08192811302244734717844e08ac0c1471591ea22dc25c4713892e0ffa388c8ef05c60e42286ca970a1a2a5237fc5f709d11bf60fb8215160e0f9a378c79d0eed09de13b8c2b181a305a377c29d19de1a142c9855707561b961c384a7075a1b92374c6690cde0612371c2d90c3e08c405d46838cda20c22aec47b0f3a07aa005c2150aba1a0c58286550dc6002a341c245001519560cf8af0894333242ee8cca842b2ae455d84a1042a239a250c13f11c50a7625088f283ef07dc34188df087e0a72325c64b0caa23ba17acca7194a0bd4373c79711bd1b966ad82568dc707bc05b46138c2623ba370c88110fe14ca2e6c1970b991b7e45a87c911191b7654b811515291b6e02e87a511c11b2e17182da863306141f8853b0631186630c88e880bf017c35f46c7916e230c1e640ad91c6061429280ac8d7f010401b46bb8a4a13a235cc8f5116e129235bc97309c5185630a88de8d6723bc31f848b08291abe42586a482e723cc42c81730a691ab635281510d451a8625a812f0a9518ee0228036815f031405784de8073062401c85ae8c730bbc0d486390d5516ee47488b5024d023e24f85ba8107023c041400991620022079c4e50c76145c07981a88d0f33bc2c986230d0b33fc6728cea83472c640d18b1a8a932c1c23643eb91ce1704244820687bb0f74200420791ce15244c1854a83bb23a4177845507d503be0ee80ef040d1a0e14e804f03ed1a060d982ee8ae72c642b98b1a833f2c640cf8b1a82ff238c0c385b3008e05fa33fc8e30a5615cc276467984ce0a0a333cb411691199607881a88cc7043c47046618faa197a004c8650011))) (q (q (ReplayFast.packedGroup 6 0x3ba1f7cb2f07dd110e597886708c10ebe597855e80172cbc0058b3b16a50e1e4438386875b221c1d643838522315a1bbcb2f16710d7e5978b3683030a4462c405580aa0e0c472412f8f1e10fc27040ff8f1e183a06ec67d1131036e324850512e21b2202ac8f501fe0a6c1ac834f06ba0d6c3fc88f10de6015447488c311ce17bc24581210b7e17043c7866d08aa196c06d80bd10d611ec31388f281b719b43fc88bb0c6a029421b84ea80df0fc429d853280ab03fc47886f50de6266447a829b06b20d3c1ae835f06b61fe442a88b107be0f541e888e70bde122c09781210d4212d43c78857110619b422181bd01ba02f4392886b00de0be447f805501b610fc07b8843075d03763c7813f0bde0ddc15a80dd01b60b7c0378181033a2392221c66d11c21ea43a0868d0c4e23ca1d7c2ef0cb50156292813f00aa1cca057c0af0d89054e3d484510d8504be1ad8359069e0d740f488e480ab01540bb412181da202207fc8f1114e23d41ac834f06ba1fe43ac88f1114e23d41ac834f06ba0d7c3fc866d0f1e03fc1ae8359069e0d6c0f488e481ff226447385ef0916160c14682970c1e202409080ff07be2274450833102720af405d86bf00ca196c18287a706a2194c47940ff91ce0a3430786a1096a03fc09f82ef0662196c47283af00ca140c2214121869e0d64473848b0bde1e3c146860f10120d741af87f902a61e3c3fc84bf0f5218341b385db0c2a10c431a8185024204bc28087cd11e5054e470815307be16141988139057a23cc0d5878f11ca078441e805d087e05b4270840d03261c941f888048eb323a43c788c30cda226447385ef091623cc3ac8653101217042df84550cb61b343d488e111760a343098437014a239427584df0e121c94462c1af057922ee23d835d06b60b3c05e851e8eb3239c45187591175230e1ac834f06ba0d6c0f488e4917723cc45f87b9115f194c29a44438b9e0af2182c443060a0dd20a9c6a102a603fc16c82ef086e210c32d458391ea0d641ae835b0ff22154479865311620f7c35080ff115e0bbc2c182b4915f1a840a980ff05b20bbc21b88ae916323d41e68945078922be42186c89157230428c432989c20ca405e82ce8e8312fc21184ea874f238417e82ce85b31a8415d41c387be12d20dec2d112620b62078c0f1012a04dc1988335074e070c0de81e30e820e7a310c5bf0c4122a61d78330914f23cc3e58660914b02f429448098a9615441ef8808808b011441e411b91e604dc21a8131023614b244fc13f0969226e05f82ce91331e0426286f0826f048409b839e8dcb221c2ab86e491171f244794889965e219c23783ef0caa0f9a2d4c5a91845221e47888f31a8623046a24291989a0a4462688f10df6313a148c8ef0522313a239cb6508e51aa62428885055d191647a87c9098d0abe172896d055d171605e84bf0c8a07aa0f1c5c5039e23a2062c1e3018a264c354458388f61b321bbc583095e13840558376910b12d41bb854a8a0704e4281488391de18dc42b471f91d22d5c5b1871e879323d41ec828d07890ed647a83fd051a0ed21e1c8f507920f0a440c2e710dd21fe3b08cec83b3080c0ec416382ca058a2ccc599042d21de10183d9067121d65b581cd16d921ce16b895505a921c617e80b505a521be17e80b505ad21b643388e115021b7413e486b85360b3a3c4c70f0e0e1bdc3c482d68d0f1e1c3cb82d884d3219c134868690cf294c05e8a5490272d2c5af881290c717ec617485791de1e3c245843c90ab0f6418683b5128a0f32429c2e3016a0b52428c6730cee06121e4c961079109a613480ef0a1a2a02296c39f131e14b2427c16702d20af2074c8df021e03a2426c8eb0bde12ca423c24b16ea2e223aec4a30eb91ff609c833080670a8c01982aa84971ff412542178ffa085a12fc7fd04bd159e3fe8566800f1ff400348358f92218441a48438a9612d426f80a506ed20fe67288f304fe33b410a859319b2128466a841319f91f7e473848b0fbd20f6060805d006d20e647882c5044903a646f804701d1137647a88970dee1372399c5250e6520ce47a8707097120a625f85ef0bcd199e5bc84730932199a40fc8e708aa1542124c2ef049210e430e47d990961f642ee83308a7b0b1429e45d18ba2239a40ac8f1117e127428c4579963215e458d481396ee2cfc2ad480f91e614cc4cf853c8b5733e467d841319aa16aa406ccf519ee206c3fd480b8a8625bc2764809866204fe09f88e6811b023404c8612900f00140d4405180a20ce2394c0910e51105e2488416900b051c28048038a761402400c8f50e1e12e23ffc3df07b2131a3fecb9703ae2e5205bc0b7160e2c3a3fdccf50e8233da3fcc86111e51fde26185de8feb239c44b848b027e17bc25a47f187fa1fbe146862e855312fc47040e191be060c05d80e081bf021c06f80350551017e0b2805e8ecb1d9410847ed91ca05840c447e9899213340c2419d833a066447f447f88fe098a3f3c9010b8622742a5451991e213944cc85188fcb11ec3ce82d88fbf239c44b85f70fb91f3e579847111c62c8c592819f160a11b23dac8bb09791d7635081a887171d741c547278ca623c2387c70f11e1081609a82048d7703d43da464b99f20a222b2c60501f115862b2856116d62db45b18b57128e2d5207ac4e301ea13822c5c0bd0a3d) (ReplayFast.packedGroup 6 0x77c47f45ab90a220ba229c53b08a5117614682e30c3d023646f84df011a11722cdc5ab19ed114e474849f08a50a462cd829118d114b647985370a5a04c4280408f917e14ec047420b841607ca45ac65b0c4e019423d81009153075c28f48a7910e01161158044914323cc29d85da913f06940d38716913b057c0ae818288c3118410b488184420b9c440895d10e101160af80448c5b18b467a4811902233da44cc67d1055224e5c0824a910f0a6415e87ab085d204e24e83f08f031e04409486798e631e210ec28d043907b60f688de8bef31f42fb484387b209d4458483f91d214ec2a640ad8ca602b2162c7a1058912062c6848090432144090818489cf1e3c42284e690131eac458471b85661c6a1f7c3ef0a8116f663c8c8f0b7917f659f846089cf17f4273417b82fa244c0bd41ef83de0d7a3e7c7cf06bd1c0e25f86050e0520160f384b68f031e045ba41c985ce093a094c12903911fd617082d6880321142fe863e823b2a5c08e8a9486670ce449c833286f7180c12642eb86f60f5417581d508011f9e18b87ab0cba173a3efc04d06fa0b9c38b824e8fb317bc392851e8acb1fa42b247c78bde09323d6c3f109511e663f388e68f0312645ab445999ea33dc1e98349068e11620a7c8f30c92053c29a442f82ba10ba253c1e10201073e1a38338839b2dac5b68735039e0734241419999da160c2c98cd919aa104c253405d83320172399c27f19d908fe032823e8e631ccc270465195e6238c4728b07033e19421c1c3830e611d66615866482532a5c0948a948ea3055c05a879882af02f407c414f82ae053a390cb8d04bd1c0e2f785288d7f2c8c1af466598820e0a328c46d07dd18b62338cf68b7b1efc64585bc8c5715f42fbcc8f05ea1efc24d44a1988a15d40c082f518d6163463e84a08be70fbc5a545c38fb220ba2dec1b90b2d148e1f7855a8a07212c41743a5874a2232250c76309410016002845e89631d8469884b0896b33ac6338cd918f20ae2125cb89049512c667684a799fa0eac372406d80da23fa24dc58d0ec2120631584a088cf0d1c1a48186888b10dc35241798f722184222405d83a605e2021c05d0166010a232c7c90759077e0ef8218888f1c2415e44338a4614dc280442f834a140a1e0c52b0bda13b409a8550860b10bc182434f99ea0d2467b43198bda239a162c77d0cea1dda15dc8a1113a240214fc49b0901054e3e488b30e89054609e82ac826f166c14841218c621cf208dc185086613a2081c10311c103c647a8897088102b620d815280ab0d6c3ac829f11ea23ac47884c10986239c245805511c60f041ac88f3015a0a6c37a828f0632149447482bb096902b61a783590eb2015447183c111ce122c09088eb0982130c47983f111e21fe405681c7117e0c642e185bd0ca2129c1ff84e50ea21e9c20d862d106d02b602a88e30eb20f0447388eb0982130c47983f1015a23a43ac88eb06b60a7c02a88e3017a23d41e088e7091603c408d81c30ff20d3c1ac81210982130c47983f106ba23c4329813702a2161418f42bb87be22c20e1c8f5051a21520a8c8e7091612d415d813f11521bf208dc8e711461192078c35b0eb20a7c47a88eb11e2130c473848b00aa238c1e0835901e20a6c14783c50a4a070a078c8f30eb223ac26084c307e2239c02a88e301e20c6433040f186b20a7c3ac88eb06b6015447180bd11ea0f041ae84bf11c223c44728151079223cc32984c109860fc4473834f0ff223a40f0811b01e202b642486610159078e5b581e316d90546473848b114614bc25a40f191e623c432988e70916054440482b301e20a4c16284470cca0ffa078c8f10566239c245880911d212d415d813f0dfa1afc078847b0a350ec6039806e853f1d6405e805511c60d641a7835d06b6239c3ef848b0bee225c4758723098a130c25f846709821c0c47083b1096206f437e8331053e1c821d8c8e7112e17dc22084b107620cc2102cce519b6167467582048a7b23cc45a806e886b04fc27443ad8cda17ca1ccc8e3087621241cc4335812a1462102ccff0759054619c833507be227a08fc1510879046e47988e7091601544718359069e0d6c3fc852b02360f7c1498339058a206c29e8535023e2084276411b91ce238c295811b086a20841024759909a239a389c8f10eae1c4a3a0c57505e91cce05582e485bb0be416e82d28187122c45180c28bb7176c47946fd8f2e1e0416846ef893a11fa1d3c4bf098a0e9a35fc7970f020b4a306c58d0ec2183233cc2890dc903fe24580fe8c9721043368836897b1eb425e40dd8de6037230ac7190c1f06cc2d9460d99da336467e8ceb0c961b920a7c14f0b3d176e45f822481b7036c0d445bf814a137a2d5c811102e2402037c8f300de06122d2c5c10b7e184a2cfc6c912e21b322abc55711e1015602a88ea8aaf194c2d544a78b4a167c29943ad8512155c2538387075a19e22d5c8f10f52127c45f85188b3b23cc6728ceb0b55087e25383ac80ab0d641a780550fea087c2ed859d11e1176e1ef88930661167644587c71119165e443883e842b221c10a4583910e1bba2b8cb2f10ce1bf2250c88709410a46148859c8abf0a442b843bb85220eea0fbc86703ed11be4338b2f0b2d11a64338b2f08d111ae433846e88c3219c597846a87cf219c59783e684fb219c13e40ef90ce)) (q (ReplayFast.packedGroup 6 0x1d7e3af87671201107e3b2824a8093107c478403d807a012438c4879830607ec198447780ca1b0a197c4d309a20bc40c2832f08ed21c604380e4906708cc49545cd82c21732410c3710ff91bae04280e48b6f079c2db43098c0e0c2230fc8e502c20e2430f44a5934a20b2109c4a50dd6084a2a4c55911ca2c1c58785488fc32d2438f8b650ccd1e063ce867d0ca61b0a3b9c0bd059d17361b885cc8e6f122c3c787368ecb09a42ac8b0f0d7e2d2c221878111cd017602e88e28ddb0eac37242db85c60b6a373c1af0e491b2e36b87e088c32d5c230459b8b3633d2253c8e10126129a0bdc17b11c50be618082f9033919fe0c185af107913be10085b28923237c3c7840c85db11ec04a84ef11c202d408a8108826f303409b42638922098a0d1c2ed0dcd068658c8b1b11ca068c0d044fb812a13ec08045078a0e23d231bc8f50e0e10a22b4c66d10c215a2314c8f5116620ca30fc19b00b610122c4c8f10ca622aa2b4c6530f521b0a276c66d10960dc441a418f841a063a1f2c87910f60f92256c2350b8900de11a8036894b178c3768212806f00dc47a88e711e62444252442d8cd6187a1a0c43b08490cee47a82f10859096e1fe862881670a3c4104037806e02cc46f85f5098a147a124c33b06821cb2028c0510661086e17888028237075c40240b3816623840318037061a0e241fe82fd016a184447385ed100a045408d80b311c20ff405a82fd11ce17b44028115061a18440318037096e213c12d892f03ce1b2c3b987750eda040c424809501aa13b412488f082370db4425836f0efa19d406a84ed0eca025410d84ad05360a3447883bd02d225dc31886370b1215a415e8585035e046a256c30d07fa18441c4836d06de212c3be85ed0cea03544708115016a0bf436588f10efa1bcc12442738cfe0632124c3bd02d223b44bb863704e623a2059c037126623c201bc30d07fa184448f8389061a0ff4059836d06de212c30888f1126a2384031862910e20bf405a829b05320a5c17688e70bda20140658037030623cc32984ad0e2612dc0f3818d0cfe0922256c4ad11d1247e46f85f508761e3c1cc891f11be17d425f851e923f238417e891f05360a3447888e70c12122c05e808d100b23840318805043124d647385ed12150926336824881670ff405985ed11cd02ce059890b11c124760f3891c8167213c49a862911bd00de0598036926b213c1d385d692671bcc16249318c0a179a497c2e7109e0b6a496c8b9097906560b085b3032924ae02f8182925302ec16849278ae615e40d441fd8c0207f2256c1e10959249644b83bc87830f04473471391e222fc38944ed91ce14ac27681350aa1248e29588d6894b23d444b84a4885b22cc21649218bea1f8a48fc3a70a3d1f8e392851e834306840c3476b8fc623d23b2c80502010706268876a831f07044804169877a0acc3b2416782d2059a029c03f00a6063a48ec147031115262a4891b8caa1afa48cc601096d18a611a8628922f17b428f476f96921dbc125437386e607a22a4c4710a920d7a48ac2f10e791ca6470810d0e51148629b85209023204467a489b85fa226a0b3c16703051a8e21d884910a21a8a489c5ed1215244637b88f0921f19b4486c8410f7220da457cb3f169222bc47346618fa21982252c4a5134e1102083c8e1021a041a485c51f130212da484c2e70e2e1552482c5ef098a147a467cb7504bd0bae077826915020bac535439f8a6a261c1cf445391d222fc22945098bf6233a271c8df086e1424271443191be130c218477f897e1dfa2ecc5d911d121b646f8a6b10d9006600c8904920f266442b4905802e006c0bf4903988a060247ecc5f0b4123ee2cc849911cd23e6473846f093216622e1c5c3105523de24b854c826f308c22b81368ef30b9c0de42df85be0be416a45a596921de2139c5a50ad1095e1398256858b133c16245f78aea17da350c6a111cd23b61ef88971161010e02182be839301340e448dd85de036a1f6c4cf07d9236e1778505089e0bfa142cc8b05090b6e05a82da91b317fc6174081834e0202350c48b0bde1a821dbc97b076d103e54b840f1529235e3108550915f15043c0428391e622cc457426784ce0a0a14ec8eb0bde0a7246ac779049510c646f878f086207b225dc489092e12ea469c5dd0791030e47385ef01852346077846c919f30bc466cc4506ed232e63985a0888f02d422382d09193303442a480f91e622fc329880e8b7319342dc48c798fe323a45ec65b0146187242ac24708ae19920b8c8bd02e11d964bb851c8a371d5c28d46ef89821bba2b4c1a9056612ea06fc8df01be23ba2b3c01100261d92219c7cd086509c62b38270800f001c138455f8ace15a21c3c0070ad109ce1c3827284cf0e1c13341818302157a3e3c18118d90dde0c08c6a848b09141bb40b7816e0dda12fcb8f04bd0d7e592835e8acb159447547a38aca23aa1d3c0bd074d1dfe3e388ea88cb218423245c5898a1712097c12f11bd1c0e42a88f48db701c43bf457f80f61e8a217c07b00fa15fa175c70311d50abe18b842e81ff0fcc17540c581fe23ba055c2af11bd008e05580c48043008423d80230db607aa2dcc7010b7117f6023810f0336015c03c42178bfa085a461c34106860ab2410c3f11041210e3d5884291770a34429461f8efa1bc20efc8e10e5a) (q (ReplayFast.packedGroup 6 0x225414a464b884e192a33bc2e30b3919be42d88650bc5196611e8708879b0f7c43e83cc81cf239c24280e6846708cc0f445858dae0bfa2a7c8e90a76200c2c2854e85431b5c32c41db8402076c150428391e621841414373806e0dcc471465f8dd2197a330c7c90c83218441546258f922184415461f916612e22f0c49707161d3a2efc1b9119632322e6c1e701f1171e2f785d28b6b00dc47142db851a0b6a1cdc8690735167646f82ad10e2061a010c06500421b0a1cdc7b10735161e35386aa8acb238c09e819702f5151e47a8379085113ee47988c111e1131e33785de895710ec2fa84ea88f317bc4754245848a2c6405b825d15e62bc44a18b1a806b00d446f44418c0a03e21e0c3c111c505a60b488ee883f0bf423d872706a1086e039821a82cf059c33f43e787ce107a06ac0d511c510b649088ea883301ec48a440391ae239a056c79d083101c603880ac88031bcc21643fb920a23aa1b9c22306e50f76302882882431bd409041538dee054a14ac8f5098e26742204081852a02021dbc8e9076e153a1d2c1e709f50e7611b8640872b242c47542398e02198202fc23900bd0e46448840086ff1be4377429f8df20a7a181c1a306050c461888c84861f01d403e88f51166100a00dc01b002e068215bc8eb0bde242a131c6971819094642584a4841f21642f041cb90c2192a02cc861121d00ee10683a4804b0164012803a82fb11e4131416d8b6a238a0abc91711d503de0db840681cb16bc3f840e1846a154a027c04f0f9223ca027cd0511ca094407b83890aca23a44ce839d1a0a03dc2b288e904a2187c47281610e1a23ac1c48707046a1bdc477899d0e1e0dfc473839100c2013c1bc81af03960dc43ff8395098e0c3c1fd83631216247c0eb858711be03842e6850105c6051c0ab88ef05c634141b8816d066208040fd8187041e0adc072415782fa064419181e70666055c0fd803503050c3e4738d0511ca03dc383823504a21c3c37b88ef0c220f74171830e87bb247c46f439d91c20784031871d0fd90e561fe81768397341411a88e5112a131c1fe8177861a1842027c06100ca34140b0823511de19dc266872f0396237c02788a901c2225426383fd08ba02e41ca40e191de237c1718d0506e21ffc1878177064604e419981fb01c10e4647588e71a0a03dc2b288e904a2187c47281610e160e2438386f7133a1c3c2028197072223ac47385ef12150e46485839d0fd2171c1c8439d835e341411a88df0b9e23bc171816107121ffc187861107fa131c2c38501123a055c01a818303f6082c0198186872b12ac30843919a0a1c743f6437f91d6244c47342d191c6212421d839c84a3238c4758d0501ee1c1c11a86f711de1c3c12888df0aa6238448988e68563339466d859d19d633fc33c425191c6212438588eb087617d44ce89210fae0dfc112416f91c621241ee40f791d626742b287070dee1c3c38588e701ee238c23288f281ef23a447282511a0a058438e866d11de23cc3e488610ca624341128837050605bc422812b0ffe0ac432988611a0a23940b0866d0bde189407b82e305a103de2f7812b1a0a19b43e48861106e194c28f80bd0e4a04641c8866d1a0a0d741ad83950aba189c34a82ef090a03dc2a343918fda019432d835105de1e9c24283068563237c17182b10bd2106431386c30dfe0bbc0f381e10b8e0024470838b09ea0d5a158cd050c4a0b42072c37111de0b8c0438391056206740ea80e4883311ec3d4841910e51bfe329886111ca066c68281610cda189c36182ef00ca06cc0c485b308ce0d64100833285a3162c439847b0d8601940c4835d06b60b4207ac69505de1a4407a42519a0a23940b0871d0cda23cc3e488610ca6089441b828302de04ac128866d0f92218441b88450ca6239447782e30dfe079c0f086250b8e002447085e90f5215a446d84f507160d5a128c8df0bde18940c8819306ba0d6c032825108f61dcc28f471d9a0a051c1c0882504491bfe68288e502c206440c987f906ba0d6c03287db0fca1b0a312c1e7096d0c4664381230c490c3e682836306220c3c494462f912a131a251c91d04490c9625188e6841f23bc1c88085010e060c0c381ab0ea6083c3ff4323864a04f419182a500661caa2b2c5650ca623ca1fac8e307bb149437f40e587ea0f72033cd0506d21c74317403591de0b8c042875101ca0a9c01a806686a734141aa83530c5d1d4647782e3010a0a8a353c96d0d4d128e24284a28e5f19dc3fb40ad90c202b22b2c8f30f921c1c37b88ef0e1a2674387870b1a0a209c495807311d61594470872f12aa0d6c1b4875111be130c28f85ef11cd1cbe38588eb125601cc2b288e111e61f2438386f711de26743878d050e5e23ac261851f0bde239a397c8df05c61cbc42981bd08f60d741b58225125e0ba23a8c8eb11e6341417187510aa621cc23d8861044a1b0c497c0650142247407c492b91e61f2445083788e5f1d4439748279a0a19dc413853c858b1bcc162477f8efe23aa48fc8eb0bde242a014c19100520622488c8610f222262252c4a5105d240648e818b927e062a455c5dd061a1fe4341487b91e222fc24b85188c3b196c04e861c8aa70b8c4374081810a02020aac8610aa505360a681550d891d9e63f857d05ea163423a8257043e0eac67e8ced0ec21efc3b2c8671921) (ReplayFast.packedGroup 6 0x23a45aa84990d75078e0f1801b0af2120a10dc0770a4a086a1f2c00b169e15821efc3790e290ece3e4850687272d3c5b1866683ef238454086dd03ed0cbe47583098c0a1dfa179cb5511d2002c2b1856109322d045a642db80e2106c43083f11055075e0eb8394809311a402442a7984630ac1c1422f952e143c54a41eb8bda147a0edc80b11c504c647082fd00550036413800d11be1304261813111de0bc447886f70e8a239a0c4c67b0e7905c605185be8263003446f87850262218400688df0982130c17880bd104e131425f81db0cda20ac47888e1045e20dc0b8836b06ba212c18681e71092238c430865305e20894141814702560624231806508ce1a04364417190c20bc4336883710562124471884b061a05c432981eb0aba107c31380a900ca1a2c20c81850f0a079c4728225050614b40a381cf0c2a1412117c00d11be130426188610c95076e43082f107fa12a2098c13107fa003446f84c109860bc443084a882f723940f381471201058e157865c8263003446f81310b8a23bc478815311cd04c633882350cc1035e1b8816306d900360068464810b0b9c11482d2801b04c40ed83fd11e2035c0ed88e307fa23c4042800d08f61ea447088bb11de054c47340d78e1e1c1c38586f706f21fa447780a110c22384429841e801b04c44788653104e139406b841b11e2194c41384e503b60c34471886102620ff4006822f02e223940bd82350c2105ee06b817b0d8623840508659030a00042bf8821030502160ed8131061a23c40068827099e13442698755065e238417880010412021429887eb1042239432c818282631f4c0d781db001a23c441380bd0262039447786f70e8a239a098c8e5035e076c006807700e623c432983fd104e133c383879d0eea23842988131054e2184079c0a901e50a9e2d7830d05b618442da88ee826314dc3e9850102620f92117c7bb10c219b441b884083b721843e4882b0cd905c63e4808587be1ffc3d288ee809323ec230400d801a23bc478815311cd00ae4708063094d0036042800d002209d427788f1104e02f427a8625009223c401584ef08f61e7445d404991c21334267828b08ba0b8c1b5835d045e2394430865308ca15a40bd851906ae238c032839308a6069c041840507b2076c2d9402b810223a4478800d002213d4042827502e2025424b85670766239c27b88e90f9223c438387431122054c413830900920b8c17982a704120cbc2a78771005513de478815309ea0034008827509de06b405e828b08ba1d44174862704120284177841909ed05c604088e909ea1f242778011001a23c441380bd02e2209c47887070e9905c6145845d05d2189c05086b507261dc436988370a76211447381710a9913de219818489eb13bc05e86710fde19d2277c3fd0cda18920bdc4f709ea1b0a09cc8e3027205743fe84ef02f50b5647183d90aca057c3d588788347068c3b682d490a31594156482987b2073c1cf4827916623c23a7c33d0e0119465838245001607bc5a7856114d609a43288b4b08e61c84138856f0302311461785ff115e092a20cc07d06f21062375c8df01761baa21bc5e90e9d02a605486c2804710dc01184de904b067c47247c18dae22f23afc8eb0b8a17bc28f46b78f1e1b2a015c6010ebd009e01580270e31107635b841c8ee3216441d883685af19c43b882d68ba3026c2e8476b91ea1bdc3b5418b831606222f1c8690c1624b21dbc7e10e4107f647483b70c0e07f20b8c5e30f8205c207bc0f706211c9e3938c848e9b23c4329874c8c832d5c5af456d91ea0f1447985dd061a19022b5c56b0ada16a461742db8cba0b6a3edcb3f0fc11f3e4128a8101de1f3c32887da80df19b44798653024201ba0d8c37f016504060d881b5020120964128a6b04d21f3c32887da904b239c47585ef072911b6134846c87e70fcc1fc88fe8c7319b431a410380c60bf4081444585de111431c44a18bf615bc61783bb09411fb622987048edf2d5c59f8b810edd169644985c90b491f9658786be8fc70b9c49447dd97021c823edc8af1702092a3e0c6070bc51ec632e85528f4b22cc37b888c8d5b10ec356475991d6181412640d58cea238c42480d48d772d8c5bc434190920d021cccc2308ae1d6206ac8df0f0e10ec1cc80d50d751d3e30085e68e97122c275442388461c22271c62309c51616430867d1061113e22785848c3f187c47a47098bde1c22054c0a90d99039e2f780e680df22fc1bf806e8e5b214441644bd9172182c42f84bc8cf319e447a47278ebe321a38ec41b0cc11c6e4308898890721d4241873486571e3c19540298052061a217c7d10c9e10ba384c4850155001608b8573000a068231dc3df07b20a521b7c36f07120db22e5c2f10c3d082e1b7805506d907d60fa820a8b2b1f74473413589f622cc2e588f4825b04b409a859488cf0f6423381cf066e04f40c341cf8402073a204c40911d518a631488f28c432cfc4738b5f0a822d5c17586508927078c249422f88f61e94439416582ca08bc31d44bb89f622cc1e1449389321cd4474800310ea061a0eec621056612ec0d441218f96048206dc493024e077406d431991d60c641ca439f873e23ca380c8c30e5916964738b3f0b4919e63e086788dff101c00183108ddf1f8c47546ab86f21d2a353c61905dd19fe147871a8cf3))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc3c7848b11c610ec2f788970dee1054318812d083a029c05281db0a4a1c92096c8e30a5604b42a1407b91c62124478807b06ae130c47a83f506f2102c39184b886af17bc28f434f91e2182c30184fd09f20d5c1c583e30351090e2f788910c7d08fe3c586d30d4907ae3b3834f0c21076626284f480f70a3434e88e3087623c42f7866d063e0b440b7884903b2028c03d870307ae13ec0f588e90c0a130c2608725047e0e3c22d85c1092e0f6c2a6824310c20fc441b41eb8bde147a03dc69d11c605bc0f5807b08591a7647188490cda1294479469b91de1bdc20e41eb91c61b0435e869b006e23bc471869b095a07aa34dc849105d1a4e05d845c82c704c40b1447f81660a3c23f468f91ea0f64404468b817a147a213c841084e20b21f1c75b07c5097e5ab8b5f0c42097a344c20307b200ca13bc8d904ed078e42381e304950b6605282d88d03305c085467b91da152a280cce518be335463988f110c6233463e8c8f0a021efc33287611856120460b8cf519ee211c1a38819092519a647688b107b20b62002c5f3000a11c2212c4f111c10afe11582be8147029c051842482cb02f439281651189199e37a818888f317cc23c465f950213fc53f464f853e02ca297c8e30a5e0c7a01cc35d0071192e0b086608c671a2c418410b8ab2042a11cc78f0471138e67a8cf710221e4c40b84e28c5f0474235462996ae2d7c47488cf04be078c310cb3f0a4516f6430878c814b029405182388907163446684828b771e0c2684317862e1ff227bc8f50f7613da2d6c5cf0b910aae477820307b20aaa109c607042500fe01f87188b5334c40068d2e8a7f1eac476409191c2024408683c68a171eac19c44f58e0e13d2280c8ef18be123463385bc86ef0ff40e14277919a09dc1bb448398fa1d8c376447996be092a217c5dd0c51108e5c088e511c6067c0f785f30c42092a20ec92511dd0f3e47183710ac90e6e430878080b7066c02d807886cf10145a087e0847317bc3a540f387b222c2073c0e711cd0186186806080fb200c0c2407b800223ca007c00f0b9204ca000c4650001008621188de800308e4477828d0cd203cc03d830d11ca193c1fe807500fa238c430859f00420d9c471823911de0f64146830d00020e6c03a807d06f223c21cdc42f1042120a1b3c36706f223c21b3c8df0da21b5c11c88ef07b219a43e8864f000214fc21786890d1a0ccc473847906ce12140d4881b07360f3c27d85348737172447588e90c0a16ea010c6d50da6218411c88ef0cd21f4432783fd047a00842e788eb083a14fc344868d0735107603a807d06f223c21cdc39b001a237c3e888e707221074285803a81e723c43858861085e19a432787d100f608e447783d911c20ff447888b301e60c34141881b0666119447140f38bd603cc23d85010b5913d63c384f480f701ec03e86e90b5223c230bc30d06e2066c23345eb8c2e23c22d6c8df11d6003442688e68a0301ec45d88ef0a0116a631985ac86f708a43bc435f97021c820c0c90301620602185c4bf0bd60dea145c0b90515042e4668377016316a4615409391c2024c03182ad0162042a161c545123a15320ecc13f0a5e0f640ec426984d20d7c583846c852311ec2aa895d05a5062e0c588e484972cfc4738847049612645ab8522845708444794227852231e2108c717045221840d687ad0e2e08ac15e8615044208a40d682270176227c33880730e3a18bc23d82c30786162447880950c4e0e8c10886970d1e1a4c4738089115623b4185462f845208844308671094a1a5c317865311e118be2cf86c900ca129c47246178f3a03ca30ac8ef04060f643a8461198fa15f417a876518f21d9c3df8cf519ee066440d81b90dfe322a2ffc8e114fe143423545fb8d7e1954077419984fe06622e8c3790c3d172e3bd87768a1f148c32a850e8a3723c424a851a8b7f150438f451991e21ea428c45b588da148a2bfc87700a21caa2b8cb5f119d03be077835f160e23421dbc4710be6209457840c58c7a228c48380c486132a041848a6a875f0ebc1db44638a6e15042b0871f08c50dde62383768ad7311c3e34181988e06022b3cc450f8d156e2ff856a8ab317fc618454f8bf615aa12fcb7704bd092e5bb824a848b09145a64549848a2d3a005c245001502de05b8b4c8a8302dc5a74537816e002a298c5710a81143e2b8855a88e315c45a5426984d211c2283c2690ab103be077847086df004c37540238046237a111c5cb11e90186111836e80430184010450180fa197a1c9c39311d506263e581888207040c47044f78c5e23d2268c70911bd072e3dc81ca87670ecc47a41eb83d623aa20bc6f9082d107620e88de824319cc090407180e601c220cc08b0ba10f963d087050eed001e2688a6b04d215242688a6b04d2156405b8b4f17020f940038721167e1f82179cb8104d2156405b854907ca001c39082f3083110e621c869d0d3605a227ac66b0de113be104820a89a7212425244d189a212fc54080ef0ab202dc5c0854907ca2d3c2698006808708a41fe804289a71f6c39044d18bde12ca1c9c4c30e8d0bce58388e511c22a0436e888885d72e04583824511d22d5417982eb000e15241c944838ea2060a234c70d0c2d0ede2b083b688c71c8400343b7876e001a1c9c3930e411186077855888332d3c5a58472880b) (ReplayFast.packedGroup 6 0x1daa22dc6710cd606f2103c8e9117e081c3534447982e0e64633442591c21b745408b8111f110761fe84f6847b23d41bb88ef07fa0c3411e88870cf5064e479865310c223a445f85db038620a41cf814705de06cc30c85b308ce079c02b8192883331cc1f140098c0e002220ac2210fe9104647888f302ca0e6a200c8e916aa12642b840a18bde1cbc01f80a087df130436d40a7846208dc053431391e223cc0b28568829b23cc0b2872f07e1047e66a8d3118d231fc64787bf0ec2160c66c81b90626322a079c8f5051a03ca029c6c5029a047a014c0530051036e30280da87c733542af854f10c60eec3a082448673233c24c862884930804124833881ab237c26280d4848b335422b862d090504a609481da8017002c2b08b3f04890c6e18d800e87b7303461184570a1100660eb801887ab305c1cc43cd960e23e2094c847025209f20d5c60706e9030e2838b0f066a11ac0d580c2878f050c106438f887e137a0e6c84708d604741c181cc871710fc3de41a18ae615e40d0402191be12fc04b802081631f0c208407584fa143a039c567016215aa00ec07300ea1e8a00bc01f003a005c46f80b50ced0e0e54b851515290aae3c782ab0e610da65b58b6d06ae175446e409b8bda022c04d8922869b308c46c834c82571b2429a8533025603d209aca6b04d211b42f988d511d212645aa8135054d0d8660c8c2b07050d662f4891884230abc108435796da10645b5434d919a115a09ac13518310cd648d82688343201c0d0431d8be62e0446a431398e631e2123cc0d1192091c2b542f9840e0e9404f42e588de2e042cc42e18a821f6c3ee42d98f7e34c424d422b85ce0af411542cf85ce084422342c98be62c1c23542c391d2125c2e082c28397072c47940a18142179a160c755080108ae115892885571adc318872484c323d445984dc84970fbc12541ed8cda07b2112c0810f61030611e8659107a030421f836109c1081e47488bf024d008604c802083db189447a41e98d0217da0edcb5708f1070e479865310c214d40958224835711c432a85f2831b0e7444341778b7e118c39084a082d30abc253818282cb00fc3c241358c42166206bc5f304bd031611a83fd02ed030e5af81e2817f238405a8090814f238405f81310305014647a82f10436174201fc05111ea23c401f80a70bde147c032836906b61c8c20584a2814f014447a866d0cc223ca028c03f07fa19b447985bd10c20272025c8ef07b20df410182e105561a24110805104de15fc025824e814b01a4199409d8fb21f2c254407b81861a8433f403f91e200fc053803f11de23cc430809d11e200fc477807b055e1e3c05288f3018a0584186866d091617bc0328121026a0a6414b829b110e16bc06b81c300aa0594392820908661b2c0b4409d91d223c403784c3013904d647782af11e60c341b8816103ce019445888ed07a20f54096805502f60db40c6823b047a16bc09a81ad035608943d988e08357019427f82f9017e129a096c8ef0f1e082448386b2818b23bc24585ef112e1bdc00682d8814f23bc2f788f50dee16e418e86ee814b00fc47788f101ba325c68280c519aa12343c7848b18be01ec0cf845718e6197c5838461161e17ec2f788f302a6218447a8d31014e02744748b570b7e029415785dd11560c544248af31702234439084630be62d7c125855b077615d417a812d05320af444e81c303b619746068c230a0104b647788f111e6054c47a82af1a62218464b866d091a115c032812d03b630342808c2304c208dc0bd85c910720f0a096c2af11e223cc32988ef08ae019409688f3192e23c4477848d017e226c1678c2308f6140413186cc825b238427884f90a3202ac2d684ba814b00fc477878f11e6218447880a7014a054c47a86530cda122c03d85ef11d20abc0968299052e0a6c15e889d0356070c11b82c9058207a447788f311e2029c03283a50db61eb20f4c8e109fa193c2cf851b0f9a14b417741db84221a7c0f6409d91e62184478865303ce019430288bf00de238404e8431016a08e408a8219078e11ec19a41c380ca173c09782e5107a1092096c8f510c223bc3c7848b11da19a44cc86f910ae220c44284eb013a1a641f88682814f130c26087ac807f00fc0e588f2807f01ec01f80a711ea23c40e188e900ca0c34479886106e2076c14683d90d8e17bc345812d0f9a1f2c392851e825b23cc329866d03ce08941cf814702f614e438c835d025a185a0edc23503d1029e05384c3098223cc0cbc8610f59029e2f7851e807f23c403d8065014e065c205803e832f1774254886111e5029e053807b11e201940cb84ad017a076a0cbc66d0cc223ca01fc5dd06b205ec112403d807a065c01f8336805f116431680a908f600ba0edc3710cda079c20588f30ca6072c43087c9070214d431d814702f604ac0e7871906ba16cc096c55d036602a428240a78bde147a051c2090406161a03dc8e30bde01ec42480a280f723c403d80a705a205bc0ed40a791e201ec47780a711c610ec0f380650c1208e427888e1016a04541e380950db60b44159884903ce13c403288e1016a045410c847b078e025403d88ef0d3a23d4186878f0916238c21d85ef07ea1ba447988f511c623c42c483130de61bec1bd83cd0259076e26188ef0f1e1c94147863102d104b61a68206814f)) (q (ReplayFast.packedGroup 6 0x1cc2bb82f5192e047c09b88e909322d5447086dd15022c1c172410d82c20f3c1b8830d01fe02d417183d90fde22ec00b813909d60c042d7824906dd032600e88f30006032401b866d09a5032600e81c5019223c2072c01d11e6000c47180e5006e19b426940e591c600740e288f10193218433688e9038e21242f6809b010e0a3c30e82070da61b5417786010c0e12243cc408584f217f2003c0e50be5000e474849916aa2a0423088e111e200742468c970396335400388811846115c2b780c911c62bcc0cf80ef167e2e042a087e116921c8446a88d9120604242cc8c1906c201cc2bb82f511e6054c698808507fa0fe463988810cda341400e88f102a634c443081cb01fe0b9c05a848d192e335463e8c8f0f7e1d842c18cd90372322c63c8c6718be0f641018ce519da164c3768cfd19ea33dc19f870110320d1c1a48421000604fc2e1400391e2100c40f80030cb605942ce408591c60df402680ff110202d42468c9718e631f464787bf0ec204341468299052e317c44e8c6700ba31e464581b919b208546828229010a0b741808ce507d21832086c65310c219b405a837b03fe16f423d8627102a1a5c2d541098a46039658388d081932384440866d05ce23a405a801d11e2071442488f309a622fc0aa865304520dec14886fb0c4e139428b820708aa1b542d381fc813b23a445f82f8810f19b443088490f82194c3898121117e0bbc15983ff0c3a12743d7403d91e2059439781b0805f10e421a401d839600bc4778087013a238c1ce80c915e600f414682af044a29fc00e88f318e603140cf8c9719aa23c45c08b0719ca0e540728d310f92218425440e58bde29ac2f885e904ba03bc2a0871f0e42303463088d103b61a0429b8561070e153c1dd8c7d0afa0bd460b8b57097a341433684a51076128c64787bf0ec2066467681b90b26322c3768c7919fa319c2cd88c9045e085a052ccd503d50076479802f010e027447180c5003a181407c84c9032d00f60e5802f010e0274471839d0192303447980c51a0a2bcc12e819f1702318464b8cd511e223a45aa803d11d2181424f85d908a6007469885a90f92029201ec49903de2c1c1758ce50a820c2420285f30e4223542a78681182e0eec01e8c671192238c0cf8599167e148a064c8ef051a012c30a87aa807b1d9c67a8cf7069200f2052c6ab0b021d6204ec5ed0729021e01788ef051a238405a866d0aa6096c043816311c6134c479408791de0a3401788e105fa02d412d866d07b20b8c47984d3010e17bc47188e111de1294402884b0192033406882a302da08040a84087839623bc01788e1051a19b417e803111e6096c2698881181a2e0454088e903de238c0cf86dd14d60b2446a8c1708c21504202872118c21a0424c853716aa158c1c3854f07762bcc2a98c9719ca067c68286dd19aa094c33085fd1a6218b43b38c67079a232203ac0a50ea500e6474849916aa2e042cc8b3f00e900c647080b511de0434043810900621c42017cc6111de072c66a88f10cda23cc430802f0626036c5838a6b0072141c4718af303de067c18b846d0a8230345c085f308e61c841ed865310c219b42cf86d50f52113c2b48ce5013a003445987c9072a03e40e185f1069d0276477866d10c2036c01c845718462e043288a6b160e2bcc23686530b3e1b4c25e8c61192e34c41bb8d050f1a0b6c25284c9108a16c4211859b09e100be47988610cda23bc47080b5005e020401c88e3055e03943c6809d11c202d4477802f0102072c479803911c60abc0728d05170223c418b8c0d033e2bcc54084610dba339422b866d1846318453581f7066a1504436847105e611cc2b7872107760f6c59f824b182e0e6463380670cc234c2033cc9719aa1d9c67a8cf7069200f66398610807321842328377065900be47088f310c219b4477802f09ea0ff43c6809c805f238405a827311d223c4479865310c219b40e588ef07b200bc33087c908ca13b4325830d0fe220a41e784ea805f23bc47080b504e6005c5358a8108c207dc19a88f1039623cc18b819f0dba3394430828d05c63184698802f08ae308c474849908c214dc5aa85630a821014606855f0ade0eec45f8c9719aa0ff468284a917020b2439088d507b6305c1cc8c670ece33dc40687f30b8223da017c1bd005e17741b284a8805f34c447881cb11e6238405a8273062e067c47484991502118429b8b550ac63394329886108ae19b447783d9051a0b8c6308c9719aa120c2b681bd05d2189c0548c7300ca1b6410385fd03ce00bc07b8b07094234140338353007200f401a427391e223cc47488bf0ca6218433688ef051a0b8c47185ed10920cb405687f105d2189c054836b06ba019410382c303ce09cc28243cb91c20f2c0848065083d13d614682e311e2120c0b282e90379036e3d4844f11d222fc06d44f1888e1d9a275c37105c6005c156813906de16ba18bc66d11de0f64146837d0c2a080c18b89090fbe1b64313426f827a09ba26fc5ed072911362f68394823706b4157844d0305038e08d80e282bf057c41e44a7833e17cc5c088d486132344184846c894717a42f88726894330346118b0f0d7e150417087db04e20f6c431854f18fa240c315449b8fd224c2241c47b0f3a22ea1eacc0d07a911e6150863488df1ea41a842918f3a0a42231c8f5116e) (ReplayFast.packedGroup 6 0x5da003c8e10396000c00782af11e60b3c6068b81033e115c611801d11e2054c6988a8108c214dc36e848d192e335453581f70bf615042b083870ade00941bb8c5f18e633941dd857505ea2cfc3f08b490e420f6c63e8c8f0f7e1d8467685930072072c66a8c971846115c001800f1702238415788f3059e303454084610a6e29ac0fb85fb0a8215841c3856f003a23c40a9802506ee317c1dd848d18e615d417a8b3f0fc21c841ed8c7d191e1efc3b08ce519da164c5a488610cda34c442487c1000e025c1ab809b07a62d5c67e8b5f0dca211c1448c1719f20e6425a40078cda23c447081cb0006003c15788f3059e007443088490f82335464b8c2308ae2e046068a8108c214dc53581f70bf615042b083870ade054c012837718be0eec24680b518e615d417a8b3f0fc21c841ed8c7d191e1efc3b08ce519da164c5a48d310dba001c5ab8b5f002a2c1c235403995e621b41258c170732319c63c8c8b0372081414085a1026e2c1c024402f85da08e2012ca6b11c2072c001800f055e23cc167801d11e2054c2468cd51a0a00bc579886d007a212c59f845718462e046068a8108c214dc0fb85fb0a8215841c3856f11c21b74579847108e61c84431890301fe067c69880b5192e092c01c8c1718be0e6414687ef117603cc040868f00e60b7c6398301004a010463e8ce500ba0fa4315403d91c200bc68281cb0006003c15788f3059e2e040cf88610cda007447881531a62123466a88310bba03cc62f8b3f0073325c22b8c23181a2a04230853703ee17ec2a08561070e15bc47086dd15e611c4239872110c6240c1ed857705ea092c60b839918ce31fc64787bf0ec2160c66c81b9191631cc63c402f9a0a308c22b8003001e2e0447081cb055e23cc1678c0d1502118429b81f70bf615042b083870ade00744788153109222ac0798c5f077619b443087c11a62123464b8cd5167e1f845a4872107b615dc17a8ce5005e025c1ab809b07a62d5c3158b5f18fe211c223402f8006007447888f302a6072c42488ab01e6238400782af059e30345c08457184634c42468c97000e1904280400f91e223cc32988610cda007409088e3001e05bc245878f02ca1c94255872f0d860bb423f400f8396238405a8003003a23c4479815311c621243368155007231cc6728a8108c22bc407785410dba29ac238847310da14dc2b088ab01e6317c2f6886108ae308c698848d192e335459f83c10a620ce4138856f077615d417a800f0f820f6c63e8c8f0f7e1d84676859317020052003c849115619b40aa886111c2078405a88f1000e021c0dd86fb116a23b41f582ee802b30346398ce511e2194c47081e10dba2a0424681cb19aa078c60b839918ce31e464581b919b208143428ceb05021b942d08289026e33e467a8cf707a611641a38819021e015c24982190b3211ec287887b16ad003e47180b500860dec00a800f0df600ba01cc8f311c619b42694007909222ac33681550bda218447881c7000e0bbc30e828f010d001e244809900fe238405a88f10eba07741498115036a0f2a001c8e1016a007447888e9000623cc45f8121019200e417e80630212257400385ef09ce02843c7837f029a043403e84b70a3e201409f83a509b6034c06880cd107e21bc0b682130ce21aba003cce516aa2a04230853711d212642b18003181a032457980ef0a8210142af80e500722e04390854f033e001c46a8c170ab206040e580c51a0a007447888f302a634c42468c9719aa00f446482470aee0bd408f81cb19aa325c5aa8a8108c214dc47484990ac6000c60680c915e603bc2a084050abe2384072803917021c842a7819f000e235460b8559030223c400e848d11e600f4123857705ea339408483f9018a341417e80ff02a634c405a8017010a16343768cfd19da1d843df8c8f18e631f208fcc5f18ce31fc64787bf033206e46458c7318f10216470806319ea33dc19f862d068a02140ef41098396335464b88e1016a00e422e8c5f16aa2a04230853711d212642b18003181a032457980ef0a8210142af80e517021c842a783bb11e20074246819f000e2354340857705ea305c4798153007a238405a845d18be03146828d31192e33544648c6718fe323c3df87610b0633640dc8c8b18e631e201ecb8111d212645aa8599167e042201cc01d11d223cc01e83fd0cda16f408681cb19aa325c22b8b551502118429b84990ac6000c60680c915e603bc2a084050abe308c2b78b810e42218c48188f1091a238436e80e5033e001c46a8c17073201cc2bb82f51a0a054c698811f026e29ac01c411f98d231fc3b287bf0ec2160c66c81b9191631cc63c410d91e202840d8403d96aa2a04230853711d212642b18003181a032457980ef0a8210142af8457184615bc47888f301ca067c00e81531a6223842468c970396335401e8c7319ca043447a88f1018a19b4474830d06e205842f788f302ca2184397806f0cb623bc0c9814d0982147a086ca6b10da0d7c2538863182e240c1cc857500e60bd463e8c8f0f7e1d846768593021a317c6338c79191606e415882810b4204dc5838424807b2d5454084610a6e23a424c8563000630340648af301de1504202855f08ae308c2b7866d01ca067c00e88f111e6054c2468c970396335468285bd007a29ac436835f094e218c60b89030732))) (q (q (ReplayFast.packedGroup 6 0x158a033c5370ac10176697847480b734bc10f404d9a6211d2022cd31043d010e27188de80830aac46f403d87be23d201cc5d111e900de18488ea800b03bc00240258c0e1ed200ec30d085d0046008836e8033001c221400f86ee23d2005c30b11d5002613b834c800f09a42384003800623d400388f30012119433688e30c960062004c007056e000c47a88f111e6054c6308a6b08521f2400481cb11de002c2328af304d2141c2a08b811166001c59f83af0fc21c8440081d7001e30342a783bb19ca067c0278d2f192e3354583846d0846305c340855903da05841e780e1062229fc2bb8c7305ea02941228c67022e0124464400f91de0b8c110804d06fa080c06f824f04de05b2005c00709be238a004c50711e2000c47a88f308521c343e4830f009e054c0e588b3000e34bc61180710f52218432985d10866339429e8b0700162c3c19a85410e3e003c4718af3033e19b423685f304be1894313864b106e00941e7826303660022007c4df000d00266308c9706221062003c00311ea23c447080b511e6054c45987c9085223bc40082e3000e0bf407082d710c220aa003c00311e223d447987c90852054c47782e3009e22cc40081cb18c22a042308537001223840f080b51a5e325c611800710c2194c5ab80370cda189441b801d0c9602b44248c730c4e02a457983cf167e1b4436c826301de02dc5a487350bfa16fc2b08b5f119e3394007403791ea238c232401d820e024423d8476802b0d04471400f86220f8a004c00311ea23c447488b70012181424f854511e619143e4830f08a6160424d400991e2000c47486b911de0b8c47a88b711c202d447987c90852200400382fd01c20b5c3304007800623c447a87c9116e2004322888f11221ae447782e300120d641ba866d03da02b43134003800e007400188f307fa003c478829f089a238c1ce80138cda1ea44308653032e1334228842b0d9d001e0e5800711e60054471803d007230340628d05031a0e74579825d0a6e2e04157819f18e6339400e88f102a634c4001848d192e335401b8043056a011417e8c5f14fe03bc2a08561070e004c47980030aae0072009c5bf0e42153c1dd857505ea017400980b9034e020c49483c3101a12043b087bf0082323c04a8c7d07461a0406c80c703b629ac02d405d99aa31cc24682af073a06340228b810072303415a82fd14fe03bc5ab82f705f6031468280ff033e339469887ab0a7e060c59f88b116920f445af819d18be097429b82b505fa29fc07785410ac20e1c2df87210a9e0eec17d8c9704d6096413281f3064e0c840968cf5037e29ac09481e880b72a5413e4043806e072c00388f3002a238c01e8039181a0314682818d073a2e0457982af033e339400e88f102a634c40018c9719aa08c44a9865d0d2602ec2e486e30106317c1e1880d0aae097429b8c73091a010404a83a3167e036405b8a6b0ac209a41c385bf0e42153c1dd857505ea12043b087bf191e31f434081db160e11b201bc1cb000e23cc00a88e3007a00e460680c51a0a06341ce8af304ba14dc5c082af01fe067c6398ce5003a23c40a98d310006123464b8cd500fe06cc04c8735006e23c40018495003a23cc003801511c600f40c6839d02a608c42e48041078500de15a82fb05fa0bdc53f803701de15042b08473070e1c842a7805b0242010c3d1405b96ae2d7c4238c170ab206040228c5f0d0231f412c862b0c5a0fa4023812500b50116145868e808718142e0808e80831ea42c44039831a0e7415782e7057e08ac37180b9062a112c12a8038807b000c00e88f30aae2d5c478865310c21ea40388c23000e00544718b8115e609740cf8c7319ca054c698848d192e072c66a83130cda115c32782a106d22c1c0f7865114d6189c21986390b7e15d423686d9092a146c39082f503b6162437d88d90786069c59f85230b323064153856718fa323c3df876119da164c01c813718d231e464581b90b2e0814682828106ee23f201cc2af04221f7c0fc87e2806f29fc07785f3160e2342017c8610d050096054814f0351005618c8002801f23c414f807110c21eb2003c8e9000623cc2ab801c8007000c47081e1016a001c394806305fa086409888f3001e058c0c680c5073a1f9c430886f02d2032c06781f5055a16cc09e866d0029003e336800e802b134c2818174801f001c00e88e3006e134c4794007803a23cc003800f0cda0ff42de84a502ca0092007cb3f001e23840e588f1000623cc00e81531a62001c1fe895d002a115c6118a6b05e615bc5c08a8108c219b42698af301de150436e847108e61c8460688631206067c436824b182e0e640398d0519ca019c6348137160e0122012c8f102421c9432988610cda1cbc32d86c30d2a00bc23f40158cda16f4157886105ce08441be80450aaa189c36c8697039216ac0fc8642800f000c0078b8103960abc47888f30ca62184336801d02a6238454082cf181a001c00a88f311ea23c41bb88ef09ce1e3c24580c50cda0ff40b2830d06e205842f788610ca6048432d83510dae1b443d38305047a0db402a8209025a23b414d88870bf203042198724802b13d40b28d0518be1cbc32d86c30dae1b642fe8459002a23c40908861109210ec34187cd07e21c9401783ee802b308c22b846115e603bc698848d192e3354672806f18e6) (ReplayFast.packedGroup 6 0x19b41bf8426814b168c2ef408590ce0212041cc730105028644e883c813723bc3ab84870879021e4238086805f212401740938c0206aa048c5db02f61e12047c8eb00e21c8c38a405f91be238c2fa80d48063335404182f519ca017c633864718f200c2036cc7311e23354188806c805b335404182f519ca00b2043cc171856002433284568103238c232402d98ce00b203ac673065501c62fa851e80cb045c032811d00db191c31680ca80d70bf420a404b816e019a00fcc1911ea3354630804b0216232400f400999ca23cc66a8009003d00c63df82b910fe33642c886850061017e67288f319aa32146438123091a1da44068c61010100b663c805f118e00b2034cce519aa01cc04180c105ea017e67288f3190a048c24686570159007653485ff11bd006e66c809100be00740268ce704ce104c05d401199aa15d417a8c0d1846211c60b83d518560044060801b0c5e1162009ccd90f7e004a032c11d070603da02fc08f0b22104c673405d8452087202dc5490e3d011e3d48478807705bc1bc403591ea1c1c3e4861e8063017402d402d8f7e21fc00ec57705720bd466c859119d633fc05c401b99aa030432384590f7e006c22b800f0a46199400e402581a209a200ec599044e0ae2008c56708ad003e66a80c68007003c00188f100220b12009ccd5010d003e00e802511e200444798153001e000c31b83fd11c20c34379879d0cfa194c430802d10c2004c3e683ac805b238c32c80c5110e02a4476877d002610cc1de402591e623c447488bf0022000c0e0865310c204841d88012803b23cc4788003002219f42de801382420b02008c00311e2004400e8012803f319c00bc0cd19ea33dc1a480308027004400188f30bba1c6a008c8f30192238c00188f1002e004406286368023005c47888f30192238c1ce801f002206b400940118006032447188ef002e23cc00f88f10c6e00441ec828d073a0b8c157818303f60a8c04488f10996004a00fc0110192238c0e5801711e6000c47888e1004a0dc402f8035005a007c31b402d802e0324471802502c2072c1e780110126238402f838906e2078403188f311de000c478819502fe061c0a281d303aa17f4419823304f209ec0fd863707b209d41fb850b00da0a92012c0c911c623bc0e588f3000623c431b83d9005a0a34012402d802223bc00188f30396032400b8675005900d647081e100c602fa018c08305ea31e404287bf10fe1644066804d19ee095c40d80450dfe0282016c8e103c2018c17e80b5020a218401888e302ba1294415884b0f9200b2018c25110a1004647480a5006203244718003002e23cc00888e911e21c1c06283b28063000c47988e9002223c438386df111e224433a87c9041e0ecc00680f9086e181c01d82cb0b95007e47783d911c6007c012813904e9004647a80c911c6005c062800307f6072c06488e311de23d41ec828d004a23cc470801705fa02d401882e3000619d401a81cb0192238c47788f507b20a3401280ff11c202d41718003002e19d4479815d094a212c01681e703ca173425b84d50b3a04f416a83370e9e004201ac0350f2201940c382ad008e038a032c565109620b201ac1cb11de0a3400b88e105fa00c406488e307b2009405a8063006a000c064867511e6159442584a4806b0ab40bf85b7043100b647a828d11c202d417e83d900c6238c08182190222044c156813d05aa0cdc0168343067a0fcc1e2402591de080403a401791e623c432980030f3a218433e86cd002e133c2f180250e0e22cc3e483ed02e622340ac85b10419009647988f1002e01c400186530cfa1e7443086cd0736019406c88f50006133c33e88f310c2032447188ef11e2003c079878d059a0f942e786910b0a0fc408d84ca802f000c47988f10cfa218432980170e0e22cc3e481c30bd5005e064800311e623c4329867d0f3a2184366839b00ca238c0e5801711c223d447783d905c60a3407f80b501e60b3416383f90db2173c08285fd02d207ec1998701064601ac1984017839623bc47a83d911c2000c20888f311e2194c33e879d10c21b3406488e3051a005c05a802502c20dc41e786590db217f40c3803504021d4c034850a804b23cc001891111e6000c33e886111e2194c3ce86cd11c231840648af304ba104453582690a821b74540800708e6019c200827101360eec47480250396339405488e3033e2e0446a8b07069a04d46338d05016a23bc66a816b1152147c07484a308b215dc463826d0b1a013412b8045075633f443f828518e631e206cc8f311e201c400188e9093e22fc3f6874c814b000c267844080b7016c12b4087810e1a141d58045014a095a069c52509d1034632a87e4815b335463c80850f7e02b443f8cd90b220ae40268c8704ce1da4022880d03a1033e02282568173013405c40cd810631e417a8085019716343df84b0819323cc00188490cea218441b879102ad031e66c80ac818315d432382f505b102e605c82668103319c04040bb83a2011205cc3ab0089025620383d30c8e0252056ccd5010e1a141d5804504ce02961c68ce50b21028615c83ab19b21a1204dcc230ade115a040c08318f20bd404080958b1a1efc02e887f04ae33f402dc3ab00b5024613f8cee811f1d842c740878ec233ba042cc7f1921020e63e857a810331f4648407d8a6e)) (q (ReplayFast.packedGroup 6 0x12a201cc7230fae1f5423481850e5e00fc2f3403191c6149c18f401591d623c4000801511be23d40ec40158076115c6118a690a0e239458380250a82019c606801511d602ec5c083870ade000404388e711e200e42318c610776067c46f84c1098623cc0288af308da17cc239872107b623d4178803d0a760a544478891011a12fc5408c9707c208b40ad8869081e0f9c1ea8c73006100e601d8457184629a428388e5160e00942a08067181a005447580bb17020e1c2b788df098613040cf808711e2000447a8c9700b61c84431890311e60cec1118c61009e0f6c0608ce519aa115c6118a690a0e00942a08067181a0e1c2b7805b0e42218c48188e711d623c446f84c3000223d4260833b18c20f6c04182f50446013c178803911d22d5c25f8a810a42035c1ea80c3152e2a541c1851318e6025206bc33b11ea088c0278c6118e600c2060caf308da076c1ea8c73006102ee47388eb11be17bc28f400594d2237c00285f315020084493408d91ea1c8c046401591c6239c46f88eb000223c405d85ef002a0d2a05dc40911bd0056471843b11ea17bc391866d10920eb400a8295047e216c4328141041902b647888f302ca194c430846e807702ec056800111d6239c46f803b0122023a01dc00111ce237c05688e311e20e4c01d409191ca23d4478806307121c8c048408f91be17bc28f403b91c623d401d808e8177237c47588e7015a0f7447040ad815a23a400088f50167239403181e1071223c405988e3031623cc20581470f92194c43085328167119447940ad91ce02ae46f82b711c1023647a88b7009e12e2043c00111e219e4473407994d2237c0e6824a80eb04bc0af401991be23bc00c848b0f1e1cc202cc8df00fe026435440478042011a00ecc0d14d2141c2a0806714fe00741db84730abe035c2a78b5719aa33940ed8c170ab2060403480c110aa1a0410b8c610c122bca015c8df097e238417e80bd11de1e3c015816303c2018c1d3886b04320a5c15e808d113a0e2a013c8df11c610ec2f7878f0862103403a400790c2081c32986c88003237c01388eb05a2237c00380ad11d6239c47288f103b2009c471843b0bde23cc0b28045001a00041fe860911de0a3402c88e900da0fd403c81ad08fa1c341cb817d0156138447082ef0f2e1e2c22d81bd05fe196c11d85af0f4e0c0c42e831b114a0f1c09d4079898e0612036c0f5103a208c32d405988d2086c0c286e90fed015e47188df089205bc3ea842c804f001c47888f31166002446f88e711d6001c47288f3001a171c47888b3015a194c0b2806d0bde009c4798058804f0c341b888610cda0d4432d846f0f4e1e6c36b86d90daa0bbc07a88e1003206cc26885bb01fa03ac07d851104860f641ff818f0dc2073c23381470b66015c013807880db239447388eb000e02b4022c8f111e622cc33688f111be17bc4798165001a194c05d88610f9204aa00cc8ef0f1e1a6a004c8f30f92070a003c08707fa34145c088f111d602b422b8c2311ce3034534850711be239458380250a82019c1c3856f07f6325c003808b012e06dc168819f001231841dd879311e633940b2865302f221842378cd5070a23845408af308da17cc239872107b6020c17a858d009a095c02283ab19fa21fc3df808518ce0f541f38117023a01b2004c8df11ce23ac04383fd11ca0344056866d11e217bc3c788f302ca194c2de8861024202cc1a8865b051e1c9420683ef0f4e1e6c36a84af0a521a3439d814305761cda003c8df11ce02b447588f1010e0ff447283fb192e308c22b8b81181a29a42838b07004a150403383870ade19b4682800711be239c475808707fa239406888f1015a0362003cc61077623cc0b2865302f22184237865b070a2a0436b86d111c62bcc22f8735033e001c1f3801908e60f544678c730011036633688f302ca16f443081210166196c392841705dd035633685bd036103462f784c30e5e00fc0f840cd8f8a20b2054c8df086202a2063c8ef05661e3c245861303520a6c4768882810f19b446f88e711ca23ac0b288f3015a23c404383b50196239c47288eb015a23c406380868197194c477843111be1e3c24585ef10c210cc090865b06a20a3c0598725081a186c346873b0a39032621981b0818f23cc32988df02ca0ed447784310f1e0c342f7886109ce15a4037865b06a2238447486d30daa0bbc3d3830511be122c2a8854b027e23b415d813305320a5c288838f02cd021e63980ad0cda341447888df11ce23ac22b8c23181a29a428388e5160e00942a0806711e6194c43085bd02f20e144718af3033e11b42f984730abe15bc0b285690e5e1e0432d83511502325c36b86d10e6a021c46f85ef09161e3c059828f09220fbc34686950e7620c4469851c810f23bc63083c9051a0eec2ee84bb0386117c00c8b81119e021a056c0ad11ce23ac21888df0bde1e3c06488e711d602b447980c7018a2392064c8e30876103403ac8e3087605bc42480750309031e46f85ef086202fc260851e817f21843d640ad815a08d447783fd11ce1d7c46f40bb8cda20d2056c0ad11d502e6356845e816f238c0b788490e5902d646f85ef0a3e0034479401798e6335460682f500da005c08e8c6700922152056c8f311ce237c2f7851f098613040cb4065981a29a446f801718ce215403288f88153) (q (ReplayFast.packedGroup 6 0x23cc45f88610cb61b5c368845505de101c22f849708d620fc18e81b1182e0f54630807318ce020c04282f50f7e003c15c8c7318f100f632d8351093a1cfc0c283f10c660622016c00b11e20e6c479400791e623943368165000d00ae00f88e50016239c00a804511d500a65c088f8804700540bc88f2804319b436a885b0cb5006e420866d05de11142c387970f2a1e2c104866f05460224076401196be004200ac01f07fa19b400a4017967e23a447888bf0016194c22b8c0d11ce1264534850716aa01f4012854106ce157c170854f1846218c48188df11d617bc03f809900421864192840708be2a0430086070a1e00ac2cc82ff0d9204dc3cd885d18d20aec630801a802b237c00a88e308762394479802311d6239c0b2801f061a0f6447488f1117e002c329828d10c20c7c16880070ad2196c1a8813f05de079c470845508f606cc24284970a9a051c00b835d06aa0cdc198820106d600a200bc8df11ce23ac2f786870651005647288f30046237c47588e702ca007c478800b10c219b406d865b11c2081c0f388e908aa23940b288bf0e5e00b41b8830d11d222fc32985ef0366125c2a6883f028e005c23380150f961c9428f402d85de070c409809e80572cfc00586d50da21b4c36b8457181a239c474849914d2141c5aa807d004a15041b3855f05c2153c6118863120623c446f88eb0bde0bbc203845f064a11ac28782bb0b32318409b8c670035008e46f88eb11ce059400588f111be23ac47488610cda203c32d853901ce0bba00fc00b11ce23a447888eb11be23cc47288f5116e19b41c8864510c2223c3c2803f0126196a00dc0850f7e020c13685a3014a006a00ec8e5160e00f200bc8e50336198a005c01711ce002c01388ea8017005c47588f1003e237c00583fd11ce10c44798121017e01dc3ec400b91e2005c479812111d6239c0a9801f000200b40d388df034a19742f7848b11ca00ac46f88eb11e2007c47280c51a0a29a42838b07004a067c00b88e711e6054c0118b81091a17bc3c7850d07f6008425f832f001612f40218c97095e09342798c73003900ae470802b0cba237c2e28075108500ae01c84c50e4a10cc01540398002069c46f88e70bde122c09780390142172201cc8e711be122c3c785ef0e620c5414b88ed0d420164063402d91be23ac47388e911e2005c1bf843111e606c41f888a08047239c21888df0bde122c3c7863d0046228c03d401f802e23c447a86f711ce23ac46f85ef01e21c8c259401780a2239c46f88eb0122237c00088e511d6239c016803914d2141c58380250a82019c6068b81070e01444788d0518c223bc0cf806511e63394038828d077e0ee459f87e116921c842a783bb010e2a040318b5716be01e40468c73011e2bcc2368523002e21d41fd8599192e007a00bc00118c2014401688e511d6239c478803900ca23cc03883bf170229a42838b07004a150459f87e10e42019c60683870a9e0eec477828d010e2d24540819f00c62d5c5af80790d02020c04683b918e6023c5798c1719ca341400b88df07f6239a00bcc97003e005c08b80488123238c0b7884908121c9433984a511e5023e47988490cda1292046c05102f223ca031c8e511d6000446f88e700ca00e4031808705fa17bc2c58100810f237c47385ef072901c647a87c910c212a2032c8df11d6239c2f7839511c1016e0f082a90ba500e647588df00a2239c03888e5033e31845348507160e00942a08067181a00b400088eb17020e1c1b387210a9e0eec46f805111ce23c44748039077e0cbc54088e1010e325c5aa8d0511e63394639805b00a205e202dccd500ca2bcc3e78c170d02020c02d407191c605bc42487d90ce61294479406591ce237c06880710982065a02dc2f500c900b647788e70002237c047802d034e069432e875e805b014446f802d11ce23ac471816f11de023c14688e900b6238417e808d017a13040d187250d46052405b408d91be00b420488e280b7239c19788de805b023c46f88eb11ce17bc4778001005a069c0d2865d0b8a147a016c8df11d6014447388e511e2024417e806314d2141c58380250a82019c6068b81070e067c477808f051a023464b8d0518c200044748b5506ce126419787dd1502153c1dd88f3012a029c05e85c503460034336809d046e08c402d85a5167e305c34085230b322324639802c814f23ac047809111e6014446f88e711ca02540538cd519ca31845348507160e00942a08067181a2e041c383670fba153c1dd88e9065e2a045aa88f1033e023464b8d0508122bcc3e78c170d02020c17a8c7300c9029e05a88e6812b23cc0288178806f239c46f832f150229a401b846b00b62bcc54b84d7091d024647088e7056e237a047c8df11ce23bc02888eb11ca23c401c88e911ea23c4479816508521cbc1bc875f056e06bc053408d91be0fec473408791be0fec473401b8036003a02dca6911be11b423580b915e5014646f88eb00a223bc1fe84ad11be2134473405180a223d447380b30155014646f88e711d623c4474805111be23ac47388e907ba2384048808e80a3238c3a4839309820144479404f8e661644027804d809a0eac067404f8f3e33f201ec19f0b6900c647180310075005600a88f2807702c4216401590c20e7a000c001002a07b4479403991ca23d42f780390ff2) (ReplayFast.packedGroup 6 0x11ce2394000800311d50006000801311de23c400488f307fa23d4459876a8003004c477800b11ca23ac007847b11e60034004830d0002218446f80110982130c11483f102ca17bc00988ef091602f447886530d86208c20d88a1086623a400b86fd11da001400385950352238c04d816109dd003e004830d001e000400a801311de237c00880bd045223c4479877305a6213c14b82990416082412086670dce059a00bc1af11be17bc00a800900020a5c14c88a702ce238c21f80d2802b237c00888e1097e23aa009c001001223cc478801311ea22cc46f8011017a08a447584c109860bc425c878908f623940b2801510c223ca00ac8f111e6003432983508027004405e800f001200041fe805c802323ac46f85ef0a3d003e14e88de801b23ac004800d07fa0004472800f11ca0004004800d11be0ff425685d700c1003e477830d06e5003647588df001a0adc470400d801a23d446f85ef11e623c445980010f9200d4400868b00d5003647a88f311e2054c477400b91ea23c447987c904c1002647388eb11e6237c00484c3098221843d6400991d6237c2f7851e800f05c405740058c92014a000ca690a0e237c606800111ce002c611845711d623c4003808b012e0d5c0028b8111e60f4c00483bf07fa2cfc68281790096218416883fb19aa2394583800d070e0e1464b80d1004a305c1ea856f15e60b8461588630ad6240c672808305ea16340268cfd10fe1efc0428c6718d2318409b80c90b322d5c00e400991e223cc0048006801b2cfc4728a690a0e2c1c0128b4911be23ac00382d1033e19b45c083570f9e092c3b78409006e1364247400591be0004473800b11d623c4002800f001a0fec64b88f302f22184682865308ae308c5c08c0d14d2141c59f804b070e15bc4a2800706ae022c4728b07004a0b845a4886312060044479800d0cda1892008c013051a0e846728165038615a41a888bf11c22a0439c8b5718e6321c008401391d6239c47980070866002c33688f111be17bc47780cb024200fc392824c801b239446f88e7001623ac4788005000e003c479800d0cda0c3407981650195003600685ef0965003e478800711e6002647a88b30011001e47988f111be239c47585ef001e23bc3c7848b0862004c473800f11d623bc013800711ea23c446f88e7001e0c34000800511d6002c47785e507fa1e3c47288f3015a21840b0837111c20594336836d0072107c06e865b00aa02f436b86d1041221ac2fc40138cda04842de80bf051e010439284170c25003e0008005000e23d44a288f3051a003c4718013000e23d41468001000a25141fe83d6802719b4424802f02aa0e82007c00b08ae308c534850711ca2c1c012854100ce30340038b81070e15bc59f87e10fba218c4818b4911e623c447588e711be067c0078d0502f219b44308cd5008e2a040b2839b0e5e196c64b86d108be11ac1258c1707aa01cc04182f501b20e146308af318ce0124009400f800a001c47a828d07fa00044a283d6800f23cc47888df11ce23ac2f788b3001e23cc4758007001a237c47385ef0a3d003e47780190862130400682f109b9001e47980810cda237c47588e711ca002c2f788f1000a23cc0f688b3000e107402d816506e223940b088610f920e04141835b06c6196c31d8147039e0bbc3078190800f23cc43088e50016237c47888eb000e239c0b2867111e6194c2f783510cb61e9c1778485060e0e0439781190a8d001e46f88eb11ce23940b288df001623c447588f30ca6239c2f7888b10c20d442ae80bd0cda01b441b400591e2237c473800511d623a4477843111e62184037400591d223c4475800b11ce237c00a866d11ca034400288f30ca622fc4308127013e10cc01f803c800b002c22b8c2311ce23ac00288df000223a400f82eb0ade3034534850711ca2c1c01282e110c6240c478801501a20fec64b832f15020efc3368d0516aa001c3008607007e00840078cd50036067c479865310c20354364838518c21b4457987cf07b6117c1ea80830052319c00b401b8cda238c0b78849070a1124216864d029605242c387b705de1ac43ca8623115a178200bc2f5002704dc04280a50025003e46f88e7000223a400f88eb000a2394003803f0016115c61182eb0ade30345348507160e00941708863120623c400a83fb192e0cbc54083a9077e19b4682828d16aa17bc0188179108202a40cf8ce7019a318401d83db15e61f3c04183d518ce02143df8287009e029409b8029152e2a5422f85130da2006c32d400791ce23ac46f85ef096d001600580150cda341446f88eb003e0a3447388e9093229a42838b5500fa23c460688e5160e00942a0836705c2157c2a7800711c62bc4297805f004e0b44424846d19aa325c63088ab07b20f6c363800f0046026430c8005007e23cc5c088d507aa005a011c3d90876115c6068c2310c6240c17780a30d4a1e5c01981a10ff60c746398c1707aa01a2007c05711cd001e47388e911ca002c00a866d11e223ac46f8007007e1cbc00788f30ca622fc430809f086600f2007c8eb002a237c47388e5001623c46828a690a0e23a424c8b07004a0b846068b5500fa15041b3855f0a9e008c0158007007e1cbc3028a8119aa067c22b8c2310c6240c336802d192e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a000000444000000000000000060084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a000000444000000000000000060084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a000000444000000000000000060084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 101, 102, 170, 174, 178, 205, 207, 235, 250] 0x40008000000a000000444000000000000000060084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
