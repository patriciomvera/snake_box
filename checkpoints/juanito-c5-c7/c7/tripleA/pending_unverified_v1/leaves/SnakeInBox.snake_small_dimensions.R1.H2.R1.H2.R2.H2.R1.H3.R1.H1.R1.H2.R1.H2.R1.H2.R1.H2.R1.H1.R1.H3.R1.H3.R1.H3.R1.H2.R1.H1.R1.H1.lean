import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c4688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d638c35863)) (.fork (leaf 0x1111b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd4da2342)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16e2644b817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xbc571238)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x42004)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xe8dca252)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc778df)) (.fork (leaf 0x15a29451885) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdd5b3364)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762744d81b) (leaf 0x139842))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x120890)) (leaf 0x1ce35c63887))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x14622c42883) (leaf 0xf45e13c0)) (leaf 0x1fa3744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 3 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 16 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1de39c718c7)) (.fork (leaf 0x11318d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc608bf)) (.fork (leaf 0x17e2dc59837) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x10e1a1) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xd95ab248)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x14226444819) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc1d7c23c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15a2ac5188b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x12b8a6)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11b806)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe1dbc24e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ba2744a88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x122894)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1922a444887) (leaf 0xf8dea25a)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 5 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 14 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 20 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1d232454889)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x124898)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1422644b895) (leaf 0x11662526c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xbed7623a)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x43)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14685c))) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0xec5d1254)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb3d60234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xdfdb824c)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10f19b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x121892)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x12d8aa)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 4 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 17 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 13 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625c4a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f4788ed)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xdb5af35c)) (leaf 0x1e238468891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11d633270))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc4d82302)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x3205404805)) (.fork (leaf 0x10f1ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0xf1ddc256)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c49887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb9d6c2d6)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0xe5dc4250)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128649490))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd2d9e244)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc21742884d)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1922a44c889) (leaf 0xfadee3da)) (leaf 0x2023846e861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 12 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 18 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(prev h 21 3 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ce38c51863)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d459895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f899) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd5da4346)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fe3bc758af)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbdd742e6)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0xeadce252)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a25449885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15a2a452825) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdedb624c)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17626c4581b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xcad8e240)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))) (.fork (.fork (leaf 0x12a23444885) (leaf 0xf55e33c4)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(prev h 19 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14224447889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1ee2dc59897) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12581a)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xc3d8023c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762b45582b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0xf0dda256)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb8569236)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2a453827) (leaf 0x142854))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xe3dc024e)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023e474879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b846))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd1d9c244)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x19231c24847)) (.fork (leaf 0x1822c456831) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x15222442809) (leaf 0x12e82c)) (leaf 0x1c23746c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 5 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 14 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15a2344280d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1622b4548a5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1c230450899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9248)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b22844c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xc0d7a2f2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0xeddd4254)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x13225442815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215424819) (leaf 0xb55632c4)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe0dba24c)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xce595242)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x13225c0c817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14e86c))) (.fork (.fork (leaf 0x14e25c47887) (leaf 0xf7de825a)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 17 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 1 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 20 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a626c4b893) (leaf 0x108609264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1e21c436851) (leaf 0xdc5b1360)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13a26c4981b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc758730c)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3a05406805)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf35df258)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbad6e238)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f4708c1)) (.fork (leaf 0x15229c52829) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe75c7250)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd3da0246)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762d459833) (leaf 0x152874))) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0xfbdf03de)) (leaf 0x20238468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 3 1 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 15 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 10 2 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca38c51863)) (.fork (leaf 0x15626c4788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23a43c869)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd55a3344)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4e01c)) (.fork (leaf 0x1622a452829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0xe9dcc252)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15a2a452885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12689c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc9d8c240)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x110a1f) (leaf 0xf4de23c2)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(conC h 7 (by decide)),(prev h 19 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422444788d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1121a1) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xd9dac248)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1b226444819) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xc2d7e23c)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45588b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0xf05d9256)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a885) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0xb7567236)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2a453887) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe2dbe24e)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f23d474879)) (.fork (leaf 0x1ba2744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd0d9a244)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe21a418829)) (.fork (leaf 0x1822c456891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19226444885) (leaf 0xf95eb25a)) (leaf 0x1c237c50861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(inc h 2 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 14 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 20 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a27446885) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1161fb)) (.fork (leaf 0x1c23045089d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xd7da8248)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1422644b889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xbfd7823a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xecdd23a2)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb45612c0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2b452885) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe05b924c)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422744d895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xcd593242)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1322540c815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x14e23c44887) (leaf 0xf75e725a)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 4 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 17 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 20 3 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023f47c8f5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21b434831) (leaf 0xdbdb035e)) (leaf 0x3a03c0700d119c33048050)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11de34466))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6585308)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x9211404805)) (.fork (leaf 0x1622b45588d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf25dd3b8)) (leaf 0x1fa3846e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x13225c49817) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c808)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f4788e1)) (.fork (leaf 0x1131a7) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xe65c5250)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x14227c4d88f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x123816)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc)) (leaf 0x1c236468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 12 4 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 18 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1422744c891) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x111197) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11d88a)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x5d03a)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x104a07) (leaf 0x12a824)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a464869)) (.fork (leaf 0x16a25449885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xdf5b724c)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xcbd90240)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x19e23c2780f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0xf5de43c6)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 19 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a22844888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023f4708dd)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0xdadae24a)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc458123c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1201c02803)) (.fork (leaf 0x1d62b45582b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0xf15db256)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x117195) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb8d6a2d2)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21d434859) (leaf 0x128820)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x127e48276))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd259d244)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf21a42c849)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x19226448889) (leaf 0xfa5ed25c)) (leaf 0x1c2374688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 2 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 18 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(inc h 21 2 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc59897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f47d8dd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xd8daa248)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a468871)) (.fork (leaf 0x1b22644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11e80c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1478de))) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0xeedd63aa)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xb65652c8)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15229c51887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12781e)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xcf597242)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x15226444887) (leaf 0xf85e925a)) (leaf 0x1c237c6e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(prev h 17 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 1 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 20 5 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x119882)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229451885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xdcdb2362)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1181f5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xc8589310)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45588d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf3de03be)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbbd70238)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x144858))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x129822)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xd45a1340)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ca38c32863)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x13623c4688b) (leaf 0xfc5f13e0)) (leaf 0x20238450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d639471863)) (.fork (leaf 0x15623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf21d434865)) (.fork (leaf 0x1161b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2644b817) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x4c018)) (.fork (leaf 0x1d22a453829) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xe95cb252)) (leaf 0x1f23846c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1d2394648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12681c)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xc958b240)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0xf4de2258)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 7 2 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 19 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e23c4380f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1101a1) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab354)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e234458871)) (.fork (leaf 0x1b22844c819) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xc257d23c)) (leaf 0x1ca32462845))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15a2ac5182b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0xefdd8256)) (leaf 0x1fa3846e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x11b886)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xe25bd24e)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc74879)) (.fork (leaf 0x13a2544681d) (leaf 0x126645488))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd0599244)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x15226444885) (leaf 0xf8dea3d2)) (leaf 0x1c237c68861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 11 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 5 2 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 2 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 20 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15a27446885) (leaf 0x130830))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1121fb)) (.fork (leaf 0x1c22844e891) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xd75a7248)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbf57723a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc3)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0xecdd2254)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4561234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2b452825) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xdfdb836e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11519b) (leaf 0x124641274))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xccd92242)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x12e23c44887) (leaf 0xf6de625a)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 11 2 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 17 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 20 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4a893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023fc788ef)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xdbdb024a)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23d45a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10915f) (leaf 0xc5d84306)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x5209404805)) (.fork (leaf 0x1622b4558a5) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf1ddc3b6)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xba56d2d8)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x143856))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe5dc4386)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd2d9e33a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe21b42884d)) (.fork (leaf 0x16e2d459833) (leaf 0x151872))) (.fork (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c)) (leaf 0x1c237450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 6 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 18 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 15 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1d638c51863)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c23045089f) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd65a5246)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x10d197) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d80a)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x5b036)) (.fork (leaf 0x1d22c454829) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252)) (leaf 0x1b23244c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdedb636a)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xcb58f240)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x15e23c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xf5de4258)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 19 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1622844888f) (leaf 0x105603404))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e4708d9)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x10a16f) (leaf 0x12589a)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xc3d802fe)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d62b45588b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf0dda3b2)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x114195) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb85692d0)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ce2a453887) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xe45c124e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xd1d9c336)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc216428849)) (.fork (leaf 0x1e2304588a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x15226448889) (leaf 0x12e8ac)) (leaf 0x1c23746c861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(prev h 18 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 2 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 14 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1e23a4588a9)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c230450891) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xd85a9350)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644a819) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc157b2f4)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf3)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0xee5d5254)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb5d642c6)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe0dba372)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1101f7)) (.fork (leaf 0x1422744a88d) (leaf 0x125643484))) (.fork (.fork (leaf 0xea19431845) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18e25c47887) (leaf 0xf7de83ce)) (leaf 0x1c237c6e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 1 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 13 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(prev h 20 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x119802)) (.fork (leaf 0x17e2ec598ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xdcdb224a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc7d8830e)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x9a11406805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf3de0258)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbb56f238)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a453889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe7dc8250)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1be2844f88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xd45a1246)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23643c859)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x110189) (leaf 0xfc5f125c)) (leaf 0x1c234450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 3 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 15 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 3 1 1 (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1d639c71863)) (.fork (leaf 0x1962ac4788b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x15229444885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1822844f899) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0xea5cd252)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2644a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xde5b524c)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17626c4981b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xca58d240)) (leaf 0x1b2344648c5))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12223c0880f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x113183) (leaf 0xf55e3258)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 19 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a22444788d) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x16e2cc53837) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1141a1) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xd9dac356)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xc357f2fc)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0xf05d93b0)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb7d68236)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xe35bf24e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd159b244)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x820fc1e83b)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1922a444885) (leaf 0xf95eb3d4)) (leaf 0x1c23746c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 11 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 18 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 14 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 20 7 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b446885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1c23745089d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1181fb)) (.fork (leaf 0x1822844c891) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xd7da834e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x114a27)) (.fork (leaf 0x1422644a889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xc057923a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x6604c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0xed5d3254)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2644a885) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb4d622c2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe05b9370)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x124e42482))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcdd94242)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x18a15422805) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x14e23c43883) (leaf 0xf75e73cc)) (leaf 0x1151df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 11 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(prev h 20 3 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0x132834))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xdc5b124a)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc6d8630a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12c828)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11c888)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x145683286))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xe6dc6250)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x14227c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x123896)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c)) (leaf 0x1c236450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 6 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b23244c889)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x124818)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3bc738af)) (.fork (leaf 0x114197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbe57523a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x12a8a4)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1f23a454869)) (.fork (leaf 0x13a2644a885) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11a884)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xdf5b736c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13a844))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x121812)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x3205c0a813)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x12d82a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a22c44888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023e4788e9)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c629451883) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xdb5af24a)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc4581300)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10a20c02803)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf15db3b4)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e29c51827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xe55c3250)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xd259d338)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1922a448889) (leaf 0xfadee25c)) (leaf 0x1c237468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(prev h 18 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 15 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa352)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a458871)) (.fork (leaf 0x13225444819) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc216424819) (leaf 0xb6d662ca)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15229c51827) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12789e)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1422744681d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x122814)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfa1741e81d)) (.fork (leaf 0x1622b454891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19226444887) (leaf 0xf85e93d0)) (leaf 0x1c237c6e861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 11 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 1 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(prev h 20 5 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb0559232)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xdd5b324a)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x120810)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb21240c809)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x14621c42883) (leaf 0xf45e1258)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622a453829) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1298a2)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ce38c33863)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x15623c4688b) (leaf 0xfcdf225c)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 21 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c55c8ac915b22bbc5848ae915d62b7c5708ad7158e2adc5528a9d153e038c26c89849c8b402c7ff90012006401c7258ffd1dde39148028aed14fa2c1c5498b23154e2c0c55c8ae915922b62805d00b1ffa2b6a805d00b1c962b2a805d00720162aea803d003200e2aaa801d00320022a52801cfff20062a0a7ffd0091ffe29a2804ca611f9e298a802cb11200a2c3a806d00d1ffa392c80590072002400c5928b27161e2c447778b071c8a2bb456d8acb15762aac54a8a81200b29d44e08a769c8b2c445878adf13aa2b82777cb11161e2bd44ec8af6a01b4034803900b1ffa392c8008fff16162c3457a8af71dde2a545558abb15962b6c5768aef15be2b8456c8ac915722a9c5498e4514d229f453a8a77016e124c4c14e4594c239145314eefa0063ffc5408a8314ee29a47778a62a01b40347fe8e4b2016401c80090031ffe3fec5788af315be2b6c5658abb15522aac54e8a9515022a0c53a8a6b002e29345295007a002401c54b500195163f44546500d9ffa403456e4ffd959e3f6c568500d9c9640345664e4b957e3f4c560500da016403455e500ba016401c5568aaf153a2a5c5458e4b15194036806900b156140368068ffd15354036806900115114036806900514e54036806900914bd403671c8e371495402e7fe900715313ff68008ffd150d4006802900114e14016804900514b9402671b8e351491401e7fe900315093ff68008ffd14dd4006802900114b5401671a8e33148d400e7fe8fff14d93ff68008ffd14b140067198e3114893ffe7fe8ffb14ad3ff67188e2f14853fee7178e2d14813fde7fb8df69ff337d47fbc9991be53fae7f58ccc9feb3fac6654ff39fd633227f8cfeb198d3fbe7f58cc49fdb330c7f5c99119813fa60048a0100153f9e00489ff00153f9600489fd00153f8e00289f9000d3f8600289f7000d3f7e00289f5000d3f7600489e100153f6e00289d3000d3f6600089cd00053f5e00089cb00053f5600089c900053f4e00089c700053f4600089c300053f3e00089bd00053f364cd899313553f2e4cc899113513f264c9899b134d3f1e4c8899913493f1642e800a9f87216c0054fc190b2002a7dfc85700153ef642a800a9f77214c0054fb990a2002a7dbc82900153ed6413800a9f6720940054fb19046002a7d7c82100153eb640f800a9f5720740054fa99036002a7d3c81900153e9640a800a9f47204c0054fa19022002a7cfc80f00153e76406800a9f37002c40580089f33002c40480089f2f002c40380089f2b002c40280089f27002c40180089f23002c40080089f1f1e7c0034f8d8f3a001a7c5c79b000d3e263cc80069f0f1e5c0034f858f2a001a7c1c793000d3e063c880069eff1e3c0034f7d8ec6001a7bdc761000d3de63af80069eef1d740034f758eb6001a7b9c759000d3dc63ab80069edf1d540034f6d8ea6001a7b5c751000d3da63a680069ecf1d2c0034f658e92001a7b1c747000d3d863a280069ebf001c3a180049ebb001c3a080049eb7001c39f80049eb3001c39e80049eaf001c39d80049eab001c39c80049ea71c440014f518e1e000a7a7c70d00053d3638580029e971c240014f498bae000a7a3c5d500053d162e980029e8717440014f418a6e002a79fc53500153cf6299800a9e7714c40054f398a5e002a79bc52d00153cd6295800a9e6714a40054f318a02000a797c4ff00053cb627e80029e5713ec0014f2989f2000a793c4f700053c9627a80029e4711040034f21887e001a78fc43d000d3c7621d80069e3710e40034f19886e001a78bc435000d3c5621980069e2710c40034f11885e000a787c42d00053c3621580029e1710a40014f09884e000a783c42500053c16001842300013c0e20380029e0310140014eff8806000a77ec40100053bee1ff80029df30ff40014ef787b6000a77ac3d900053bce1eb80029de30f540014eef87a6000a776c30900113bae18380089dd30c140044ee786060022772c30100113b8e17f80089dc30bf40044edf85d2002276ec2e700113b6e17280089db30b8c0044ed785c2002276ac2df00113b4e16e80089da30b6c0044ecf85b20022766c2d700113b2e16a80089d930024169800a9d8f0024168800a9d8b09f40024ec384f60012760c27900093afe13b80049d7b09d40024ebb84e6001275cc27100093ade13780049d6b09140024eb384860012758c24100093abe11f80049d5b08f40024eab84760012754c23700093a9e11a80049d4b08cc0024ea384620012750c22f00093a7e11680049d3b08ac0024e9b800a08a40034e99800a089c0034e97800a08940034e95800a088c0034e93800a08840034e9184120002747c20700013a3610280009d17080c0004e8982a20002743c14f00013a160a680009d0704340044e818216002273fc109001139f608380089cf704140044e798206002273bc0ff000139d607e80009ce703ec0004e7181f20002737c087000939b604280049cd7020c0024e6981020012733c07f0009399603e80049cc701ec0024e6180f2001272fc0750001397603980009cb701c40004e5980de000272bc00100da000a72ac00100d6000a729c05b0001394602c80009c9f015c0004e4d80aa0002725c0530001392602880009c8f013c0004e4580560002721c0290001390601380009c7f00940004e3d8046) (ReplayFast.packedGroup 6 0x43744ca88fb12ae1f3410c82c6a1e715340af858d2206129487980baa207010c1f48980a1e7153480d860ca1ab1da486a50eb858e0b147598eb71f8d435e455898b0be2435c31950f9931617c487c8632a1c3066c0cb8199133e257c4c588c313ce438487590f32206281442590df132a23e48728958a207267c4c588c32142257c45588f722063f344cf895f1316230c47c895910fe222c7dc89571ed622ac87189950eee24fc7bf8fc90be218cc7898612a207267c4af88ab1316230c47b89fb0ace440c31a85f11f0e220c44890d521c626548788777220943c64cf88fb12ae3dfc3e682c7042624fc4cb8879130d438e17990e2a1ab267c4af877521a93e1e4c5899f1186159c31a85f10c5e257c45588f713f6254c4ac8f8721e243747b087750eee260c4ca81b905e6441c87e85eb0b1e013405d90ed017943f610c8341058a0e6449a90f790f60c544cb50f385ea43cc4cf90f711f643f47e6895f1156262c46191010be244147b1883511ee27ec86e87750eee260c4ca804b017602f42bc8e610c5e406488388831122438a883c99f12a60a9410c82c6a20b267c4af88ab1316230c7e4910311ee3e9c7d590f112a5440e4cf898b1ee23dac3178fb112a53d8e4c5899f21e643f47e6895f1156230c7b1883511ed3b9e7738eed068d3d8e4558f630c1944064cf898b1186159c31a50fd933e262c46190a0a1ef43cc4cf895f1316230c4ab895921ee265c87e90a11f9943fe16589f1058d43f6441889105ea43ee1a389f3068543de4af88ab1316230c87b90fb0c6a17bc7e6888311220bd41a3887b127d43ee4c588c31f6242847e650f99e26186287bc8ab13163dfc3db90f11f623f342f78f330c6618647bb90f59e263f22879c99f12be22ac4c588c311f2255c4ac887f1f723f0444582f5068e0d0c4f9899721760e644c3893f1efe1edc3de898521e215e42e3901501da406c30650f1931618d431785f121df3ddc7e450eb82ae267c4af898b1186428487590df1f9a159c87450ed9cc24062874c15f130e150c2ca50eb933e23e48758958a1c3267c4af88ab1316230c47888f321c2256487490df21d73ee47e0815f130e150c2e550e9933e257c4c588c312b2289c4ca884f21ca437a873c7c31f91439643f888b21c708641a150e19316230c455895f11e623e486fd0a1106a3f3286ec98b0ef61dc47e485f108e618ca86dd0a121b3159c7e650d79e26186286acfc90f8623ec4ab50d3906a43464208fcca19f065c0d5904aa19b16842d58fcca197263c0ab90c98376279c0dc50c7919a23144c58363133d431617a82f721870fc42c650c1852e0a444c290bf8836265a85ec5510a7e3f3285dc8ab127942e62a385391f9942de14982c8a16b146428a8983130a019c04880eca167263448284cb0c9d42c63c187810efa02ec0258994a15f0ee44cf50ad9fce3f2a855c9870a8616a42e550a984aa09247e350a7930e168c29f85caa14b115c25350a3876e267a850c98b0ab617bc31a509f9312152c84ec4570c19426e347898ea13326744788a2f11dd425e4598988a12b263c0ab81c0a12738ac71d4e459c8a354a848ce451aa1423e7228d4ea11b39146a64fd79fae3042845cfd7181d42267eb8c0ca10f3f5c60550859fae3022841cfd7180d40368068b9ca027404c5c45081a0262e1a83fd013170941f68098b82a0f7404c5c0500fa01e2da283cd00f16cd41de8078b64a0eb403c5b15073a01e2d82805d00b16ad41c68058b54a00f401c59c506fa00e2cda801d003160141b68018afea03b4074572506ba03a2b8a7fecffd15a941a67fe8ad29c97392c56250679c962b0a7ffcfff1569405e80b8aa2a0cb405c5505001a0022a42831d001151d40268048a66a0c340245324ffb9ff6295282fcffb14a541767168a3ea0b7266c48650599336236282bc99b117541564cd85fca0a7264c1e1505193220762827c981003226b400d504d865a0e9c166504b8d26263a824c62702ed411e0108980a08b17b4820904386b2262a820c5ed0bf240fe0bb898aa07b262481dc5430c1940e60cb8176a06f22ac47950358ab2158c7e65033933a40c645588ea9d570b1475582c8a05f164c816c55f0ada3f32815c995038e083c0ef5029932a1c943998997204f071c0ef50258f6a24d2811c8fd1271408605380370185407e18c831d1f9539166a48fd91a953f5e6018fd71809402e8038b3d2016391280cc0ab015a262c7e384871fbe3f22803d003200e4062805d00720162c22801d01d20062b9a803d003200e2baa80ecadf15c2406e80d898508aa11844c180991301406e04e8095130211644c15019960a2c7458f8eef15fd400e8018ffd15ad400e8018e4b158d400e7ff9003156d3ffe80b8fff1549405e54e8a9f202b40544c2841d130d405603489810832261a806d013201a2e2a809cb7d1fba2dfa806d00d16da2dea806d00f201a2daa807cb5d1faa2d7a806d00d200e402c5ac8b5b16862d148078ae91612391459d9011965227745954e459c8a2c82807cb4516862b7c4eb8ae0a017401c8058aeea00f401c7fe8ad8a00f401c7258ac8a00f400c8038ab8a01b3ffc80650039ffe400c5534fff9ffe40045494fff9ffe40247fd8a7d14fe29d453b8a6714a629344db8a4ea01b4034801900720163ff47258b411c8a2c8459f8b2b1652)) (q (ReplayFast.packedGroup 6 0x2624455921aa17f0c4418990bf0b8949a615182a71f8d499e31a898aa307152c8c1526583861a4a92fd25f1305498e4c19261a482448492fd20b015202f292ec3f110961632862c2f3218a265292dc29701e1496606680d71f8d495e4ce8781218e23c292ac721105e2292929c123022e3f2a928c5c90b8a3f0485e520b930647bc8e189cf2415493e1ac8374a49b059430b524b8dbe1ba44d152498356197c4c652478a1e0a5c8e55245834e06bc4c792438cca262a920c98301420234060523f91fa257c85d523d931e06840dd523b933a25bc47a52398d5a1ad48d552378ede1de47e4523592ee21b449a523381be44d47e352318cd6198c4c5811702c244f2724c99703f23924100522f823a04844d0522d8cba1a42915c98b23da05dc053811d134148a622692278bee183a912c0ef1309488e4c083d114120f328ffd1ff11aa262a910c98b02ca05da90fc1f9132d4876131899ca43740ec4c45219825a3f2a90bc4f1130948564c183f10f0e129a909c25b1f8d48464ce80a901423f1c1a7825b06ed483e15689a0a41b0234905c0971f8d482647f8389133d481e0fd8996a40b47f44da9046a40747fc1ac920191e626728ffd0c706c226728fec9811cc639ac00d51fb81ea26128fcc4af130547de4c591ed0bf205944c651f5933a1e248e651f391d626728c8d1b5232242ba8f8c727132d47be4c180bd136202fa8f6c175131540de4ce88bf206d47ae1bb8a0306e947a61ba899ca3cf150c4c351e5930e478e2a185c4a3c3062c4c651df90f2261a8eec99703a207e28edd01500ce46044cb51d98bce1a5a84bc351212e26728ebc997041e47560e381f8a3a7267c0d08359214547463b987671f91473e4c284ef141613b28e6c99d108a23aa8e5c0ed13094726049808b1f8d471e7cc8f91064646b44cf51c5931617b43378634a38702ec4c151c1a20602ea8dfc043017546f60d081970346267c4c688fd12b140de81b899ca377267c47e865d12ca25628dcc1df132946de4c389852352268c2758f010b8d46d6441887f1f9946ce1a8860ca36305cc4c551afa03640f28d6c88b11223f328d5c4b30976268a86cc55b21b146a6205840f1345469e4c3841b234b21e42e251a38e521cb41a051a1931e25fc8cfc5e70d1d467680d8616a337176c2f289a2a333057c2ee81b8a32f260420a91958d360f2a8c9c191033206fa8c8c88511023f328c7c211068143a60ab90e8a31b263426c85b50c95462e4c5898d0bda436c8c4c5a70ca1461e86388c30cd645c28c2c1a70332450c2f6898ca30711743065181930e21bc2f385c4a2ff04440899146a1b7262c86d8634a2fb261c43385a70b8d45ee4ce88ab12e223aa8bcc45d0a96185a8bbc78922eb09b44ca51738bf217b489e517182e2262a8b7c5610bb216528b6c987108220d42c48fcd0b8a3ef42e6516b930226ec00e8980a2d31ef48805051932e265434e9050a2bf457c6bb515da2ba37128b3d15f1af145968af8d7aa2c745746e35161930a1e9425f84eca2bf35cc7f08d74a2bb37047f38dc2a2b7262c0d08170a2b345047e485f10c2d43ce2d390f2a297262c0d0914aa2af0a8c14082caa2ab06844c581a10332069c4c685ed0c65445e88b8d8aa2a7445c6c65151a22e363a8a7cd9b055e36728a6cde10646378a8a5c35902e145264c291411f9212dc275514786360c5c7e551458cba1a4a8a1c64f1319450622584631f9144fe86388cb1182262c4cf81a9214544f60bc898aa2773f7c1a78238a273261c2e285cd1f7a43ca89bc1e313293ba64cf83b31dd20c6c7e55135898203844c65133931e143c3475131869227941a250d19312185447888eb1e7e2324868512f84260b22896c98f0a2a25f4347512b83c22652894c4cb1f91449e12c824f1f8d449632b8692a247097c4ca5099a13223ac7d488391f99448612b824b1f8d40c64ce89732061447e2e48986a23b15a4095898aa237143c34751198f461eb47e451179b0e3f8c6c4511587c6444e29e8596a2231464347510f91722622886c1a10385442e0dc898e9dd30ecc77483b6a21323c44ce4f638f62440643c89349ea71ea43dc8fc89e93267c4ac89571e923d4c4d150ed9efa11fc7bb898b0342441e4ab899ea1e7167c7e650fd931243962f68614a20b1e0487850dd91de28dc47550f18f0e1e344ca90d584320b1286fc5ed0c29435e031805d13413a9673090eb1d4a0b12870c199032e279c0cd90e121ae210486f50f99dba3f2a86fc99f1316230c4af88ab11e623dc4fd81b921be153487c90d521e243744c19105220616342f58f87132a086417982c521ca43f487987bf132d44164c1854d0176406c30650df8372267c4af88ab1316230c47b90df0fee435434b858521f1437e2a690dea1e3267c47d90f112ae1f341634f878eee1db47e450df933e262c461895f115623cc47b90f921bd43c64cf88fb12ae1f347bf82cb127e27c44388996a1bf437c4fd899f12be43c416582191f0d43c67f289f1132e21c440b86990432265286fc9fb133e257c16382c521be3e1e4ca87770eda3f2447d87cd12ad437e7f282fb21ca205c36590dea1cb21a443a8340a1bf3f9440b90f3132e1a9c3548981008a077a879c295052224d286bc157133e262c461895f1156210447988f713f6153486b815f0b1a4354879898307e2) (ReplayFast.packedGroup 6 0x84c4cb821f25063f047e288ab127e1ef43df87a70f6e261496182cb25ae4a248e590150e0a261c34e85a70472263492c82a9054e49cc93e898b03564bba944cfc51f7a087c1098219132a3f0c4ce90bb130a4b0c96b89972036261c2d39289212a26344c18981220a026c475860d0c2649642dc8fe10e0a3f243668f1d09554b6610c89950426087c7de8fc51f864b64971898525da24f48879187131242ec9178987212a2604048898306e64bd62a190c4a45f3f0c9768fbd25c6261496c928312720a64165922f258e263c2ee8986a5e718cc4c55187a5c6261496c92ed25063f0c7de893905320b2c917918701e6276c4c685a7130d4bc64c684c70bee450a8c3d2e3130a4b6497692831f863ef449c8299059648bc963898f202a2624974d2e9130d48be4c28fc31f7a24e414c893d221e084c4cb87b70432265410f8fc11f8a4b5c917901501c61c144c3869d0b4e08e44c6925905520a9c758927b11c20dda917cfc51f7a087c1098219132a26147e1893905324b5c760893d221e472c4e88987212a260404d89891f8e42ec7588376a12b265c34d84170e094a264c2899701224bac94450598c36262a976c219132a084c4cb821f1f7a3f1497689810d361c1420b8986a5db4bb44c18fc51f7a087c1098219132a4b8c4c2829725864b5c96c9283059608741069059212a26342d38986a12b39d44c280d124b242544c35059930a265c7ef834f013608e48e581d7202a1c1284ac5a7131a4b0c7e08fc31fc20aa41538eb31d6249ec939899f143a262c0d590951312169c7de854320b216d49775059931a3e6c7cb925d218a0dec82c90972366236c30a8447078a4b2c2ff9054a12b28744c582f5212a48bc8c38374a5df150c2e285dd0bc64b9e0de898ea5db3f147de821f042608644ca92e3130a0a5c96192d725b24a0c16589971f823f0c4c385a725d64bb44c687050936033434d869d13024b9c92c926905523acc758899f24f649cc50e898b035647b40b292d113114bb67e28fbd130a0a5c96192d7132e169c4c692eb0e0a1a6c34e898125ce496475991eea5d7261480a8417239602444c052c383264b0a974c5dd23c54b9e146809722754afe4c68657257d4b8e7e28fbd25c54b964c1803f23de3acc90552e38426087c4cb898708361ef493c52d98426265c10f8fbd1f8a4b644c3841b0f7a49e2970c98f02ae4aba96cd2d9131a169c4c352df9fc63f2296cc98504aa0afc1248219132a084c10f8fbd1f8a496496b8987258e263c96c85dd0d254b6e1bc835925294b6696c89851f8a3ef410f82130432265415f824904aa496496b89891f86064c49e86070c1224e44cb87a7116e098c4c192c7131e261c13286810b8a1bec96d84951e3a1b647bd8fc8a5b7260c4ca83f109554b2e2f9816513154b6612a82bf04923ef496c898525964b6c4c78681130e169c4c6925913124b7c2a185c4a5bf40542dc92d4a5bb38041ad8e02a5b74b644c28255057e092410c89950426087c7de8fc5258e4b5c92c898d0b4e261a96cc213132e4b6420d8986a5b33ef41098997043e3f143de9278a5a3150c30b52cb84aa0afc1248219132a084c10f8fbd1f8a3f0c4c292cb2286496496b92c7131e4b4434952d7930a265c07780f1202a26e494452d5930a03cc80d92d38c2e2622968c5dd130d4b3e7108e22a59b0d641bc52cb930a0afc10c89950426265c10f8fbd1f8a4b2496590150e0a261c34d8981137203c4963898f0bba1a4a965c98501de03cc963901b131e262430b86930b66261a964c0cf01b642a2963c18f25854b160c892c3931a169c4c352c1a30a262a95fc5ed22854af670090c71c054aee3de8938a57326741318374a56f22e41c9893ca56b06344c652b38956260a958d28513154abe0dc898ea55b046408a89a0a557046c0948fcaa3e308548f852a995ea120457b4ed5868a3b541a052a7973e15a45d052a58aca268a951c2f705f226744268994a54326e4077529f932e1c0c5118700a53b0a0c1478fc6a53703744d0529984be012c8e152978332065c0cd899f1316230c9475295933e47fc9475293a002405a948d0c506e54a3e4ac899ea51b0974162528b999e1aac66852898e0a1a6c4c05287848e0b1a93bc2c9058a094c934528588e611fc7e452839f7a3f0c3fe87f3250624e293ac24704a6496293dc95b133d4a0e3f287fd1f7a3f047e28fc32506261c93d85a7130a26340c99275250a49dc4c75285930a064c4c387f30ff649e414890b5130217742a285c4a4eb49ec4c289870b4e26340c98fc51f7a1fcc3fd928324f20a442f19275216a26042a285c4a4eb3f043fe8fc30fca261c2d3898d24f626140c9898f24ea06fa941d283130d4a064c486930c76185a941d0150b4e16e4860898d24f626140c991cb01de274406b9283132e105c4c08091130614649405283a0361f943fe8fc11f86084c9408519130644848e48989059e3ac41538eb3133e2554924866323ee185a940c1930fca1ff47e08fc3131e49d40df527f933e255450e895aa4fb267c461895aa4f714544c787f30fca1ff47de8fc11f86261c2d3898d24ea49ec0c88938a4f706fc4c752798e06265a93bc1bd24eb06640cd927392aa267a921c4a9130549269249242a4e3143c4c2526f8a8a0f9c2c651bfa4ba46fc2c6526d932e07f44dd8200a4d7))) (q (q (ReplayFast.packedGroup 6 0x464e8c9898ea2d745ac823547d9fb602227e7cfcf005951ee7f4830aa8f33f740875477830e2632a3ac16f131551ce329898ca8e31a444c7546f8b96261aa36c5c7130d51ae2e48986a8d31a544c754678c962632a32c64d1319518e1b9899ca8c3254c4cf545f92a2267aa2ec4ef1309516e00d8980a8b318bc4c5545791da2672a2ac6511319514e3088988a8a318dc4c5544f8c6a262aa26c6311315512e30a8988a893184c4c4544789d62612a22cfd90e253f467e88408a8873f8c3d054418e02265aa1fcfe910bd50f67ed8442a033028c80c543b9fce20aaa1ccfe10ec950de36a89949fab3f540805435876a267aa19c189131950c61dd899ea85f1c1c4cb542d8db62652a15cfe5102d50a605f89829fa73f4c03b54278376263aa12c1c1131d508e1bd899ca8430de44ce50dda1ba2672a0fc8ef133950760dc898ea83706fc4c754198b9a261aa0bc4ed130950562748984a8270f444c05411879e2602a07c0ef1309503605e8982a81703044c15409894e260aa03c60f131150163068988a80703c44c2540181e626129ffc1fd132d3f7e7ef8238a7fb08044cb53fb83fe265a9fcc4ad13054fde00f8980a7eb00644c053f38db226529f8c6d313294fbe36b8994a7db1b444ca53c19f824f029f5c51509dd4fa64c68f3b1e7a19429f3c291073d4f961098340a7c71bfc4cb53e1808202ea9efc72911494f764b888ab12694f6e42188371f994f664c1910307ce49044c053d7814202a47e353d59fbe1d3a9e9c99504d24f461088041204d4f3e0cb81a1131a23f44cf53cd9d6e3af493653cb933a267c1ac90af06620de29e4c19703422634811899ea78f225444989a2a78b26749e1c35926bd4f067d8933ea5bb43642ca50c7a18e4b729dfc98908a240f29dec8ad12e240929ddc2912773084c1625009a01229ea988d311182d4ede9888c18a76b4c4460d53b398d231b29d8cc6918dd4ebe6348c6aa75b323c64953ab991e32529d4cc8f19214c3e9878ca2a74f4c3c65253a5a61e3282986d30d1ad94c2e9858d94a6134c246de5307a60e3732982d3051ba94bfe97f8dfca57b4af47025301a60238529d1d31118394e869888c1ea73f31a4638539d98d231ca9cdcc6918e94e666478c96a72f323c64c5395991e326a9c9d30f194d4e469878ca8a71f4c346b7538da61a35c29c5d30b1b2d4e269858d98a70f4c246df5385a60e373a9c1d3051bad4e069888c20a6ff4c3c655537da602385a809d01317354dee97f8dfea6f34af4703500da01a2ed29bbc5e70bd20d029bac5ad0b463f329b9c213059d4dc64c18eb51d5a02fa863c35b218e2672889c041009a444c4c0536f933a1e04478536d87820efc4d1536ba4b2062a9b4c9850512035c07853679306406c22e91c3007e26029b2c543130d4d8e2a58980a6c3267c7b58f6f12ad4d7e1bb899ca6bb260c1f383f713024d6e04891c2a6b30dcc4ce53578f16099c4c15355908e4d4e2f5858ca6a3262430a8f190c194d3e3d59284a69b0fac1ee89a2a697460c4c453499f623f329a3c1a1133d40e681c898aa68b211c4278340a687065c0cd899f1316230c4ab53418b1a165c41a933f9e763f3299ec86b132d4cee336918aa67326242f884470c2d4cde86c8596a66b22d43065333897e450a998c5ef0c2d4cbe7e08fcca65b267c1c1898ca07740ec4c451ffa3fe0e8c4ad532b9e32450a994cf1b1e3a450a993c9870a8a104c82f53258bda185a991c4b7097e3f22990d0150826106c8eb8980a63f068c33a898aa63b267417d8372a6371ec44b18938a63307940f589a0a62f3ae476280f2a62b3adc76080f2a627262487e8595116a4362838c381076d402e30b8988a0bf17144c34ffb930612ac254901b142a472a80bc9870b3e172a800c0db1f8d403e86c8634a00b401458c500da01a404e809900f16da2de2802d0051dde41b458d5005a00a402453d9001202e3ffc7258ffd203a3bbc57d5009a0123fec82e8a3d1476417c52689af149d403e807900b20de2cac5949071168627745a25311930e30542f18c12a61f4c3c4c69311131e327c0cd8c9ca61f4c3c4cf8c9f0ce63272988cc9f24923272987cc9f248a3272986cd691fbe35aa985d30b130a364c14c8d90a617364c3e08d90a61336e47f28dbaa60f372c9518dc8a60b37447f48dd2a603384470993012607241c4c653019c26482470852ff9bf2443c6fd52bd9c02380c95e92dda3fe267a95ed2bd25ba267297ec84b24dd4bee14b829912714aee7e5914705da0d0a882d147215d3bfe77f8ef313453a864c280ef01da274416282c91d563a847608fc6a5b34b64882899d043226543c492bb109623aa97cd0c71186428a97bc5dd24b948be093811f1341461e667869d19a14bb66748ceb0d7a1ac44d152e3803e4a26007800d13414a0e1f089a2a5774b644ce88ab131144168828986a12b029405389a0a333466484a5105a20a3f0c7de8213132e4aec7e2821f2506425c944903ca52f150c2c65105930e3ef496c899d130a4a0c4c488b31f8642ec14b92c3220a169c94b898ca20b26244c290150b7203b480d860ca5074a0c4c450958bba263a93ec08d012e49a2944c4db09ba49e296bc1bd131d4a5e4c38fc325b226747de90bb1f824ba42a1898f0b8a4b140af929703794a0e7e192d9133a3ef485d8219132a) (ReplayFast.packedGroup 6 0x35746ad949920d236b480e54cf86be47a2996c6570cc64cb2a66cfad28ad532e8da899ea99319744c654c784324a32a62d01527c5530e047809b1f8d53061af935ea97f42a41654fff84d61e0c4ce530593060fc492153a9a752349a8b1cd091a4d45766848d20a2a333546774fed99aa33d29d2d3a51fd94ec661d93b0a75f30ec9d75311a62230a2983d30717a9454e5dd8bd4a6ff4c1c5ed53a797762f6a833cb93174941f683e8baaa0f72e4c5d552ffa5fe41ea839d07320f54e069c093a9a7524c3e9879067274e4dfc88bd11722a645448ae9163260f4c1c9c2d38520fb41f497f9304a4b7143c92d50f18f0243c297fd00525fd40268048ffea9374024a4d5003a012400aa4ed00929394e068049380a75340249d4530fa0124c3a833d00920cd4e9e80493a6a6ff40249bf5117a012445a8a9d00922a545468049150a2bb40248ae5163a012458a983d009260d4e168049384a0fb402483e5305a0124c1297fd00925fd4a4e8049292a6f740249bd5005a0124012a4fd009293d41b6804906ca97b19fc48b54bb8cfe22f2a5cc7d90fad52de3ec84d2a96b225c39b54b3912e15d2a58c897084152be44b83c6a95b237430054ab91ba1232a54c9110b61529e48884d0a94b0ad415954a386ca04c2a50c38d03b5401e487848aa007400c803549da0062ccaa4fd003293d41b6836949ca93741b4a4d5293a5262cba9bdd37b165d3ffe7ff8b2ea93f4a4c59a549da6f62cd2a4dcfff166940167ff9004a6fb4df470e4ff79bd23fda835cde920d5392e6f3906aa70f4e1c6ef501da03a377a9c6d38d1c95420e8418e4aa9334e346d25497a1063692722cd331c894ede69993b6a92b34c49db54939a023462981ccff1a3141766808d1a9fd73fac67353959fd633927f7cfef19c94e6e9cd9394a7274e6c9c9515fa2be4e4a831cc351895419661a8c4c9faf2f947eb538397ce3f5a985cbe7261540368068bcca0f340345e5506fa0de41e2803d00727054a4e9498b149fff3ffc58a537b9ffe4dea7fece1f1c4541865279060a6f3293c9bc5309a61237729c7d38f1ff9392e9c78da6a0d34e3c6d0530da61a367a7fed30d1b453ffe7ff8afaa0073ffc80152939ffe4a4a9bece0f26f94c0670693009fef37c47fb506b9bde3fda7fccded1ff14e1e6d99386a03b36c49c3538d9ac24e32841cd5f271939166a38e44a76f351472250919a8642429dacd412121423e69f908ea74734f4847508d9a7642329d0cd3921194e069c08d22a7534ea46855381a752341a987d30f19e14ea69878ceca0cf419c66b530fa0ce334a7f5ccbf1fd53fbe65e8fea9feb32ec7fa4ff399723fca7f8ccb71fe14e9e9d38fee9fdb32cc7f75067a0ce3fb29d3d06719694e566469394a727322c9ca539799124e5a9c8cc87272d4e666429398a757320c9d553ad99024eaa9bfd37f27594e9663e93aca0cf419c9d2537fa0ce31fa9cdcc672735457e632939aa73b318c9ce516798c24e729cfcc5f273d459662e939ea763316c9d853b398b24ec288bd11727654ebe62a93b2a0cf419c9d7511798ae419e8338c38a2a730f4833d067184d45468338c2a9faf2ffc7eb530b98023f5a845cbfd21154e2e5fd908aa1132fe4844538997ee4222843cbf5210d42165f99086a2bb4574842531197de4212833d067262145765f89067a0ce2f4a8b1cbd720cf419c5dc5307977a419e8338ba2a70b2e9c833d067172141f68338b94a1032ddc840507f96ea41fa982d30520f941ee5b8907ca0cf419c83d5305a0ce2dca83ccb5320f14e0e5a89078a0ef2d3c83b5075969a41da97fd2ff20e941ce5a49074a0cf419c83952ff9696419e8338b2ca00b419c5985003a0064012836d06d2009419e8338b12a6f72c5c833d06715f14a4e8338afca013402494950939c4e424a95ece292125418651d9060a6f328f48304ff79fee4de27fccff925793fde7fb937a9ff33fe497f5387a70e4e0a984d30926094e1e9c39384a6134c249835387a70e458a984d30922b94e1e6db9386a61336d4984538da71a4e229c7d38f27154c36986930aa71b4e348a8538fa71e454a986d30d222d4e369c68d84a71f4e3c6c1530da61a36029c6d38d22c94e3e9c79166a61b4c348af538d9ace4e329c7cd65271d4c366b1930c9fdb32c47f65395a72a4dfa9cbd39727214e669cc9392a7574eac9d353ada75a4c3a9d2d3a518f64ea29d7cc53275d3f5e7eb9380a117422c9d05089a1124e8a843d0872769421684293b6a6234c445f69082a0f72dbc83d5073968e41ca7ffcfff2039419e833906a9fff3ffc7fe5067a0ce41a27ffcfff1c95419e8338ab320ca29e48315061a0c241745285209a4124c0aa48c261291f4d5c4ca548d87e20fdca45d01b238552267128e2721254346868899ca4cb4994a1252dba5b62672977d2ef130d4a06940898ea2b345644c451138096444a92dd25b130949469288986a2db161c8b65099a13226729f3c31127cd4f661f893d8a5d7106c97554878a86261a9b3c45126cd4d0e0cc9342a6bb0fc49ae5229a4522622916d22d131d460e8c18988a3cb057c8f25179a2f22622892d125131d4446888898ea1bf437c4c450298e5240a2a42d01b08d1520e80d8466a903405420f4eff9e8a3bfaa3fc37313394c5698a8984a62f4c5c4c251ff91fe47fa8f5d1eb1339)) (q (ReplayFast.packedGroup 6 0x263caed95d5283626244c3854320be4054a3789832382406c04980910116260499391a5132e40ec45b88b5244a262c96985ed0be217bc4c68199033657844cf8fe11f9223ec49c8f7f24fe57b49975225930e417c80a93cf032e068c0d08939131a267cace94db244a57b49788f7f1f92439c3e982caa383577449a8939116a4702aeac98f1306576c8ef89972836507413195d4abdb57b493954fda9fa2632aeac98710e621944c485432baa406c81d88b9123e518c9af92a325ba262c0cb81a303425792af6cfad220d57564c38543130650a48e19103266e262c050816b01524d7c8f4833d2b6a443c16294292baa05ac4ca82f323d157ae1af91ecabd320c441e8fccabcf2e848168b9eabcb260c0b59295281a4d248818592abc706844c555e1ab6a4964a0755df9fc249628e0c983279e56cc4c595d721b226542cb82692381577680a959d2b91576e4c7815f2839576686c898aabaf4b7486c95cf9422165aaeac9870a86065caea898d2b3a1ed4ae791caabab4f3c49d55d3a7d23f3280cc48520315746ace95caab9f40540339139130220dcadc858cab9b15244c355cbab0e417cae4c4e72395571e92c91faab8b42b49ba55c3a396277407b55c1a3f62714a0155bf8b2e163441e90d8ab7b165c50d8590ab7356e44c155bba83626244c790e1131a507445595bb21764f3c4c590fd0a86261aaddc989131e43844c688ab130e150c432944b21fa17d44c590d32ada4f3c0d181a121d23ec47da928eab730f9c88189952b6f09a48e155b5850e0a747e355b3920623e4aa75349a7d24d22ad8c54d0a763f32acdc7212b354d8e881804126c61632ad7d3d7281556b668f81ed1a3956ae9eb9428ab532bd42428af6ab4f3a8c92c55a5a7ae456aad1c8fd1275568613f8fc6ab3f263c0ab910aab3b1f043df89852b370a4c4cb5599a05a3fa488e54d19fda344c69793b522a2343c69594d0ab2f561c03395958a9e2602ac9cfe11f9156464649200ab1f1a7c9ea4fd3842e01247e9558d80c201944d0558b91fa24f2ac4cd9b0f963672772cee527f5561e80a905eab0b1894a2555838b2a4f04a375581a79e24f2ab9c99d2ae622ac4c4557f88262602abed0f30bf651528bbd17704be55aca2b557b84260b22abcc98100ce265aabbd0e7220d55ce4c389892ae6506aabad02d244155ce4ce8543131e43844c6944b21fa17d44c593cf034224f44cf956d106a40daab8d23323c155be1098996aadb21944398fccaa8b151482f941910ca21cc2cf934122da5512ab5c84b132955a698f899eaacf121c96f8fc6aab715c4aad556591f2441aaa2d0d92a89558e35c9436aac31a949f6555f8892117c7e4555d9d6247b2877cf8921dd556e2b78fcca5334a644c155598d364f8a745d207243e394c74589a0aaaf23f449d5319814e029498c93d6aaab267c4ce88c126c24422aa9c9851f924c8c2249216aaa34f3c49d554f933e55360cc898caa9702449b19404aa93260ca1489bf2815551e26184b91f9155162ca8a070b1d550e430886921b155068428c2caa7f333c0e48cd0aa7b240c431893ca9e7212ca79553b931217bc29d944aa54b15849525539a2fa54de2fa950aaa6b17a44c35221a08248844c6553383564882a98c98524b2500aa97c451130954b60ab81c2aa573e8c8f95529838a3f7aa93c9850826113ca0a5525932e1ea420d84f31f1a4a7aa91d245133d54865e89375179d547e20690cd28d954764ca8211237139867308eb51f8d546e61192cb1849546623784791f91545e6f1901f1bc1538e68f8d1d29c61b844d15515974204945cf50e78f8a439a90cc0b1015e3f1a88ed11d2431544e7ee91acaa23212ca799344a9b751bc80b94daaa1f2674457884123e5543659580d91651538e68f86ed1a39398e8f68edf227947568ea8996a9e353c44c45247a36a4a52877cf1b21dd425e9ed90d90b1d3a0674090f8aa1720cc41f8fcca4b7092492d52a1915e20fc34c942aa9e353c42ee8986aa0346b496d54ff85d60bbc7e554eb9092430aa78c51929e253ac2878985052e4314a7f950113024a84762950b212e24c482f9015248e398ca7194c2aa1714642878985052e53aca808981130e53dc8e5901500ce417c43c8996aa13366ca6c8d9caa0f378c8d68de0aa0b0444a3c5503a7b6430aa80c987130a0a5c22b91a5132e084c750901520be24c4a0254ff8a1e261414b94eb1156261ca7f898129ee472c80a806720be21e44cb54ffa9d622ac22b9404a34b105c8d25195a32a2602a7ecfcd0bea167ca2a54fba3e63ea488454f1a9e217744c354f990f224faa7ac99d0f0e4732a78c9870a1e26144ce88ab29d653c44c094f5248e53de80d9404a9eb4054033905f10f2265aa79c219132953c622b9404a32b0f948ca54ef882e4602a6cc7d329b153b69468994a9d7150c4c354e9852e0334a7290a9013644eaa65d4cb2375539e3d38fc8a9cb033492c94e3a152496e1658eb128455336a66899ca4eb49d492d522f859627ac164525b84320b12950c50f130a0a5c950925aa97f39d406294bea99b21143c394cd24a94ab6956922f1f9553867368e6528e9537e43385a7223d5376464941ea9b7169c7e654d98f9a3f22a6bc4711f91534e68f86e71a39525667e8cf9292a534aa6ac8bf11ed534e68a8d111a5a34a49da94d1a746) (q (ReplayFast.packedGroup 6 0x598c804549bacc6526a949d66325254deeb31937aa00b598c802506dacc641b29bfd6632b9a4dfa83ed66320f941eeae6907aa5ff598c97f5003a0064202a4ed66329394ea6ae696632751420eb339082a71b599c9c65387acca4e1a833d5cd20cd4076b32901ca61359949845497acce525a834d66720d14c36b33930ca60f598cae69306ad4f57345cb569dab9a2e62809d01317655a86870941aa67b0a4c99e8f82ad470dc495196a313120bcc17a899526ba150c2c896a102be5a72b52d44b0c8e51bab51d5552d3e5a861b892a305e60bd44ca935d0b195a7e2a18988ad3b26244558195031e261c4c685dd21be509c4c581a1133e48fc4af961aad3726244559404ad3322aca025697aad24364af8898a9f070a6414b89349e373c6c7c18fc8ad2b4a8cab4941b03861a0c09f858ca2f326242f69178ad2709aca475691a48a267c331865d1316433c4c652e39302082c0fa81f725c55a3e1799358a07343648169038ad1b262c1ae8edd207d5a2e0af946ead13440c01f858ead0f55a48e2945122863df499156858ce61974a135683930a4c8ca2e56818efe58e2b3fc8ab1172267417a9358acfb265c109921ea477267441688c7247559ee0ab9679842641bab3bc5a50b36268ab3ac0670542472a87cd015082e58748e55561932a0f9cab04eed9dda43e2b39c45d0a961862b38c03f130559be9428fc911964552b36cd1f0dd63472852c98307c64292b35d3a1211a457693f915cacd30c440ab906f85ea0d02a97c1952a5e2622808c7ab201b241449c5079a02641e45db900d173e278c5d05003acc6400c5a28b43202241ba93fcd3524fe34dab33cd7d292235fab32cddb21ee3762809d0132b9b2e34ae68b8eacc729dcb31899507ee29d2b31ca772cc6260c0268a74acc729dc1f98a74a01b2ec4806506fa93a41ba912cf3728cd54fea9f9225132955562ee95daabc755a44ce88cb2bc65552ae4d0152b91598613491e8acbf0fc4a04549f90ca55b485c949eacbb098cb1a565b8cba1a5a745c0a7014a4f5c7538e8aa6df230c9b7565993da5082b2bd38f270e36b46d78da92b124c32b2acaf524322bdab29c21123ab47544cb5651999e073c668564da1b25932b27c99507e60f8ca8e81c713014dae9b5898cac9b566481f51d580ce4752b25c1431319592632b8696ac8f40548e591d52afd39a68e1940b1d5e39a47e3549f9e765062882d105133d41b68368eef293d591673291ecac870fcc1f189812c83071c9fa563fa05a1652b1ec20f05260b12b1dcfdd2ad958e6a489634ac6f0a5c878563585264ee2b19c2f32c6308641a0562f8f0a1dfca3182f3132958b6441928eac572cac2638b28ac53519479094549e3f3c7c7919142ac4f4a149595623ac462632b12c99d13064dc412891e8ac4743cca2a5621a402289c884561f90e644e42a0956cab5f260c2ca858d21b2440cad7898aabb308444ca95cf106e42e2b0dc87310ca586caec561d8542265ab0dd56910ca57c2ab4d2452ad154ae7ce952aac330a2414f93d6ac2f0d7481f5615930e51b450c946aab3f263cacf81572839584e134931cac23104c2a7905eab9f573c2ca560f90e6219481a91a90aba15acab65545a15e0cc48f4560d875e4d7a8dec98508261174a0a55f39df2268aa1dcef7287555ce2f690daa31f0bcc8c7559fab3e26144c195732be61ef44cb8263042657baaf9d5f3131e261caed91bd283658344cf8199131a58144c589351272240caa255f3930e576c8de941b2c1a267cb02898b10ca21cc80f8988ac1b55cc4c182632c194f266f195131bc1526667e8d151a5a4ed49db8d5d2932525480e8cd91b5a3fc483493ad1ab64ecc9d18c3f1a5230b4688908519ee2f646758ce90d765482af8d3cf032e57c2b06d59f130a58343de8997042657bab06d1bd131e261caed960d126a24e49e488f9131655164c488b5203f150caeb531fa546212c9ac560da37a55cc4c789872bb6567c43288732c1a26048f789890a86575c4c5955102d6443c455935eac1b263c4c3887310ca576c4c283e70a8a104ca0c89892c1a1174aeb92a32076262c2c9910f2c0a4f0498f51bdaae6263c4c189872bb6567c4c2899504d246f480f899f2c0a506c4c58199131a551449a8939221e240caf95545931e506c0cc898d2c0a262c4ca8269130e576c8ef886d10fa265c179821127a60d244c083a9082655148f4501f930655cc4ca8269131e261caed941b203e24d449c93c9221e23e44c595f3931222ac45a85432be64b7280fc9832ae6265413489872b3e26148ef899705e64f4cb0689809d4b3a94a0653d3932a0bcc9e95513aa26407ab06c9892bfa1174a31910f2075582e45a95d6ab430a2cad051bd8f7a46f44cb554da38a5532b04cceb13d233a2b03cccf03aa3342b02c98f2c070684a0d5601832e506aaffc53b25a557f64c488ab269557ee59584c1165155069d68bd92a824ecaafccc2d187d57de5d09599173d5506aa08c3eabeb4a8c4239358abe74a8ca3151bd841e57ba98fd3cf133e4c7c94a91bd11c24d7aaf8d34927d246f47da8fccabdf56743da82c4abcb2bd40558af6a5e33fc484293ad185a30fc9d9527f9a3e27bc68e55e18a961642addd0e72bd9567eacf95baa44b333c3528cd0a38320ec350942aabab260c02595b6ab77260cab995bb04c6) (ReplayFast.packedGroup 6 0x5bce9e794269e8b1634a378843106e3f0c99f4f439e863d14a3755f39312261c2a1898d0ace156c2b285ed21fa55b445a90d921e6240cb0a946728aa3cbcaf956f1927224d4ad988b52d2d5bbe49c87e12885576e2cb859102be4a8c8d156c9930611442889408a4cf0a5c0ca89831312087c1f89267058a4d5cb6484512812137caed56c99306087c4c48195052e499c7508987202a150caed84571302019c4cb88792332417aaedc989130e150cb66903b1262576c82f526793060fc43bf871f0ff6265ca0490a520361144b3a8980add73a8422884df2811571e0af81570b195b562d393daad9b260cb66868d2daa48544c452b788ea5afab6ac9832d9a143c4c285190a0e145c342868d0d125b544cf92b7130e571c4c2821f2dd621e443e89972cf60a4c750901500ce26042a2926f2b9e20dca4f56eb930a087c1f896eb2da23a8414b959d05264bec7c19023132e23e4887898d0e2a3c0c93392a513165bb40ab968b2d921632933d0c507e216642cb884b27b6055ca378f3f28425bb486392669e07265c20685cf1e064a7ab76c19703855b4680a905eadd7150c4c455c7930a087cae352b7933e087c1f881b7032a063c4c48987131a150c47e92b710921c6c436859928de562c9639677116a15aca7e52b7933e063c4c688fd130e26242a1819507e243141a0887d256e51bc80b923f2b164b1c9ed9421116a16649e09294adab260cb66850f130a141c28b8689043e0fc4b6a81b70366063c4c48987131a150cb7590c5068221f4a379017258e4f6c2cc858d13c64114a2588ab2da15bae4c389890a860fc4424871b29d621b42cc89e328de4114b3b944b0ad622d4a6d56d593065b3428c850f130a1a2410f96d52b8f1c84acd89971d42261c80a806710da26042a2905eadab260cb6685190a1e141c28b868d0d12261cb6a821f2dc226141f8898908ae2604ae38ea1202a5ba603392e92dcf21e44cb55c79312150c80d8985051e0a4c4cb871510f23e0c45a905f28de40548fd9259131a536cb3b88370ad61662b6ac987043e260cb6685192dc2143c4c2868d0d120fc44c4854325a65b54750828f05260a0c4cb887925f621e44c2946f234a191c4c095c713195b562a1901520be506443c887d10ca3cfcb6a8996adcb0a3c7c19259116e5b7494256e3a1b25142b66d6cd130d5b3eb6791faadc30924b6fc2a7058d5b764c685ed21655b6e1d88342adb315844cb847b08ee4a94206924b253d4a464ce824906ae47a2b6ad67b27b61632b63c9370b765152b66d6cd2d8e25dc4b98965133e25e434586871312260c1f896d5130a1144a04935725215b564c1899d1312150c862821f07e25b540cc81c302ae1634ae788370d9e502480d84512dae561c75091fb051e0a0c06690a924d20b1ab6bc9252ada3cf4a2556d59312150c4c696d502ae1634421883729b6246c43294fcadab26241a181c3221a0ea44c594211172437ab66d6c712ee25cc4ce8965133e1a2c4c1821f07e206dc0d989872d9a26242a18451218a26141a0818f10fa2634a379017258e4f6c2cc858d13c64114a2596d1a21e22d4a1090d920855b364c183f128124d5c948c99d131240ec2a1910f25215b2679d93daad8340549745693896e12fc91b56c7ad8e261aae8d0d90b21571ea6195c6ad2b4a1492156c79312177434b96c72d2a150c10f898307e24854ae896930f0e2894b608395058957462a1898307e25024852901b08a226044c282972cea472c4cb91df2b0d5a564c189892d2a48564ce88ab2d715a56b6389830bba262434b956903865a5490a88ab2ba15a564c485431306177434b83f12d8e5a54ab481c32d92406c22896cd24865744887942128c63ab4b6881570b195b464c285dd0d2e150c41b81572b9e18b44c58359133e19744c696d110f2527c4cb90152da70a4c8e556d1930a150cac391fb23965b3e1479258aba3262422889852036150c1f8944b02ae1634ae788371e7a55b4ae88934ad9b55a40e186cf02ae1632b64c9890a86502490d9693221e5b02b63c5dd13121a5c2a196c72d92260cb6689890a865b3ab61c18f13195b3e887898913065b3c9698451130a063c4c686570cba262c4cf83592d865082b67d10f13060fc430494092d865a4ca3f56cdaad226242a185dd07e24efca258985031e263432e85f50c76267ca37904510ca21cc81696cba7b61662b64d5691312260c1f8884b0f0e49742cc924313c618b4455944b11ee431c91056c79306267445596b8a1db43b47e456c58622265ab61c68321895b06b4a9462ad6f195c32e96b6ad7f120c96f9218ad7b42a493496bb84fe0b22b5cc99d10961e1c8f956b7933e4f144c556b58cae19744c596b386b2267ab58c30f05de0d02b57c34306820c3c8a34f1ba82a3c6c90b56adaad2070ab55d0f70681554e372929e9ddb3d4ca0b4e7f9cfe3bb2aafd161130a557caa987af28295aa618893e4a9e7212ca7991b8a1034a8c1b791f29faf260c020925ea7031cbc39482c4ab9b26242a1903d20364d9c22891c30b1a440c4c1565791fa441ab32c2a305955a8eb518986accf599cb329656a9a35994b3394d0a92b5994b339494a933599cb329498a71f599c9c75663acc657349c0530fab9a598c9875117ab9a598c88b5385ab9a598c9c25079a0f23f5a9c1d07927054c2e83c930aa013))))) (q (q (q (ReplayFast.packedGroup 6 0x2f245e18be32a1a4024839907b177e2f7c845898b254e419c9d390891866311c8b393911fea546c6178c4322ca4e647f98ce32616418c8af8feb230e337467e905d088e116c6d48d5529ce2fa49789662a753210c45a942aa9cf262ca2894590c12234ca738936acc72fa44c391870ab6159c86c95072a42454c98893af274a336c67c8d172a3e4edc9528e4b1e563c946ce944329a23f24a58cceb0d6e33a2a21c7a70dc6510a7fdc29300ce3feab4dd6cd284e2624b66898324ce5bbc228845b08ae111c957901b15ee0fc4b4d944b116a52c44c5945121b2240cb31818f030a57048fd8997202a45f2b31d4550b4e261aa58cf0f2de648f40cb941d28aa450c9638f25130e53f441b8591290215ac7a59676ad3726245b690032d3a404c587949b130611445a2907520fe5a9c5d78bc9176e2f0c5f1930b08ae2604223845b2036424cb778da924ce386461b96cd195e087c6aa83f10c1217b42fa85f91316314461196f3247a065c8318937127a267c7fe8c7722be56744af8961130e2fa416282c91c1637ac9c5825d2d364df46188d031b3a311c8b393911fea3faca5885a70b5219149ed8bcf165616445ee9009271241cc617907b18862efc8b28bd9273242147f98c2d19c630fca4993b3275a3fc466f8cfd1a2a52047f2942b0d46288c3628ccf132e34dc6758cd900ce4edc67b8cf328024c5490f8d111a1a42a41868d2f1a5639ac88e93b5274641845cf8d5d1ab6598c9d49497211a3564b335481a9fa4f047da945ea9635854a329015247f4b24a0052af93023c3c4c492af284e063cab4898d247e51bcb0a857f2dc65bcca3294551df23c94304851f126e149c37b94b129015b8e4c585ed28a148fe957818f131a261ca1395691312169c2cf93db247e06844c590df0bda22d4b71523fa55e261c0c7898d0b4a167ca13956913123c3c10f899f247e23f4a52944b228622e445a8f2521e6147c29194a72d7e3e247e484cf0fa64b2416356bf933e57b44b096bea94b267c47e85a92ad2406c10f86090bda17e449b893d131656744b0819f033a3aac16282c905ea0d041a18ee12d3652947f2942b1446265c0339401262a42a47328e6b2a095296748899f0b3e43cc8d68fe706520caca52945f0562233c96f569b9efe1f4c7e452ff9e1e262410f83f109223c9c97f898b2de6509c91e940525a655a40cb969b133e22e445b88b51e3a26344c385f51e5a554c2d393db287617844b095f10b3150ee879899f05ea0d0ca1091ad218e517c7a596771dea50eaaa9c987133e51bca3285e121de5afe17a8343284246b4863945e9e5b261c4c6899f13163c9c787821f07e23cb44cb8293058a0954b5f955328de5854a3285e109be3be4964851f0a4e148c29094b5294e401c39a84cf1e0a3d6c24455538b4e43cc9ed85911dea4f047da96771dfb3d2ca2f4f2d930e1c5479685a72cee4f6c77a85909e5b1c543908987043e3cb4b0a8ef50dde164495193db0686222ca1f52ff8922262496985ed131a063c95750a5930e260c4c483f12812111c22d90a524865bbc93396cd25fe265c39187151dfa262c23d8477250a1e9caa992a5134617642cc92af108620dc0c794db1319554e4cb840d2aa53cb6a3796150bb210344d14efd94461c5439189892de6509c91e9569032e267c4c6923f1dfa22e4304914328aa3cb42d3859f2cee4f6c77a8ef70b2250dc958c25d26393bf65118989043e512c49b85f52b3a1bdc3d3928d22fa3f249ed8f7b286d4bfe4c4898308a22d144c0845b2036424cb778da916da400cb4e901324ce386461b96cd195e087c6aa83f1161e0a4c85b80672c0e0b1498a8ea12802097496490a9031e340c5958e651cda39ac5f4898d18ee527457a8c2320c241d497f938520fe5a9c5d7907b17922f145e0938317c62f7c831938b271230c46178c4718864e4c9ce8fef27223fd467094931dfa262c62896f322ca509c91e93992ad2267c7fe8ff32286519491f8cdd0c1217d42d385a91c1633f4ac0893727b62f3c9be8d1512c21be45ec8deb2d6234dc84293b7185a30fc9d993ad1fe2336467c8d111a5e4ed46ae9505176e16448a99311275e4e947f68d0d1a564e8c6ad938d2cce35649d08d2522c6347c68e930f03da3b5688e8b9eaccf4e3cb338dad1c9641ac9848de31b5625046ce930caa0b262cb3d830d24a646c41ae95051f953c467848f1120bd3bf64c68989250a17b48599569284d5bbe933898313125b341f8877f0e3e1fe43fd87ef2d925bbc4cb940924864294149901b08b6260403391cb031e261c4c685431dfa3b5449c96f3120a4ac276ac71f132e1ca410f96b100ce0a4c18a91a3068a3b54b3e967b23aa49b495181d52bb63baca1b8fcb1f6e58ea77ec98913060fc43bf96c90e3e265c14987fb2812406c852898100ce472c4c3854328025bbc9218729043e057c0ab8efd0362571cae790c5062a219443983492cfa477493693db266e40b40e98ec31dd63f744c592191f963b648b84efd9312260c3bf83f124ce1cac38c91e702ae057cae7858d108620dc3648efd1316261cb6694db131a063c0cb941aa7ab439c93d4efd9312261c4c193390ac2156c86c956d1dfa5a2c92185ab0a124a92b77c99d109645ea77ec98708f611fc23b911913464334b0a8ef91dfa5bbc7e4845b116e4f52b77c9012ddd) (ReplayFast.packedGroup 6 0x55f4b448963133e59f486c902d13160d640d095539312150c910944aacfb21b4abe887910fa265cb3e967b200d55869f695611e1f07544c053e98d6650e2b30c2f32cc146be5e885a9179d59f6b3e89832afa249413191aea94b35749c69069294950eea1d8ceaa35f260c88191c3203640eab44d67d130621b443c887d124a55f44cb967b04c65a248039103235e470ab44d57d1306098c43c89972c6a261410982c5051609fc4328873124a43644c5918327ae4d068f78980ad7f4f4c4c05527930a1444a93567dacfa150c4c4503587e22654179825d2c9d4bf674889a0acfb21e4abe89972cfa4bf42bd83f1218a265412e964ea5fb4bf443988652cfa40d4b5f886d10f221f4abe891b132e571c2c6918f0d16177c2db89952682084c1a083452d625a244cf9513284e55a40cb962928ca4fa44c6956d1f6a15ac7db945f1f1248dc9f88f4b23563c3c4c256898342509a9a0c963133e0684a1352fd90da21e443e957d2cf6265ab3ec86d10f221f4abe89972cf616542c8815f07e2463c4ca4f0588a63f22b5fc86d10f22194439887d124a55f44cb898b21b226249df854321d2261487e898d031e463c4ca83f12aaa1662abec925133a25c44b9895f133e21b443c899710fa55f447396bf042652441a2815f2c7257344c256bfa922265c10996bf1e0954461d882c6ad7f52444cb821302be5afc14995cd13095afea4882c4aa0b5414b5f91212dbd55f64368879132e26744b8821310fa55f41a0815f124a25cc4af899f2a2221cc432967d1302427c97e89950a8a084c4c195db04be4d04b1a941908262612b3ec86d10f2265c4ce8971042621f4abe8341124a25cc4af899f2a222194b5d967d2d1220d42bb96d6ad132194492941f1f6a42e4b6b567d82be26744cb967d13065a2442590d3132a444c12f902aad13260c4ce941f0b2a5a2485c92632aa559f64ce967d132e084c4258995277e261414991d4acfb43a44c4557d924a4a8cabe967d283e3ed48748988abb7260c88183e7132a097c752cea5238559f643290b9124a26744af897112e6267ca88957d02be4a8cb6b8594aafb4a8c492899d12e6257c4cf891b10e62194abe50078b1e28642c8557d933a509c91e95690332262c4c6941f119255f47e6551190da21e44cb8213133a21f40ab91312a220d0418b82f125763f74ab69007283e5244782c2c70762509a803c157119248f44c5543b8d7633a2aa9c8c913153cb63b487751f914b7e85e9350aa0b09fc15182c8ad7f3f1c89094a785160b12b5dc997279a5aeaa9fc9890a9e1174a025607ac0e54fc4c054a59b5a4072b31c515284d4bc686392f2aab72e84aad8b9eaaef267c47e9576a6b700fc9ad54e7add620cc46488f69fd726242a7845d280d51661cb910f12754c2e9ab877d23d15bb60c796ecadd72624b758fcc9ff7231c47b569b931a26242fb9629228616ec78a94069e2750247899242aa6f26744c488ab2a6e40caa8dcc23184a546c2fc898caa6f54dca2554438bde512ab6ccbd1179e4ce62d4814713195bae85e93498bea512a837c15720dd5bce4cf81a1279548feab694daa65f57b49979272ad8b1c7cb6250a59306490c50a92b2a31355a49e7819729fa46244c652d78342258c4cf5267a3ce571ab66c95f133d5bbeb77899d13062624455884b2d9a0fc44c385432b8e499c86f898d031e438496b526793125bbc4ce8983130e150c1f892151096571c4af899f2d9a48f44c556efadde499c4c189892d9a087c1f890a526ae1e1c36786c7058a0b1cace8293132e1c8c38a89870a8621e4ae393a9283a063c07380e9131a48fc81d92d3117217b42fc85f7255e262c91b85912de648f4a3f942726be267c17582ef2ad2431c1af816b0f9a517c94e947d26923fa48be8fcb082e00444c0523f931a0fc44c489870a86571c3c39357088e48dc4828937117218249578591247e262c91e942726be267cab490c70f9a5154788d3c128bd4abe17a9462a47f26244c385430b2245bcaf9524b8ac2159492590d8a14b26248f3898324ce5bbc852923f02be2624b66821f07e2261c0ab95c72b9e210c41b92af2d163c44ac38f4529b65bac8668f3b131a5674147829327b624dc4cb88b70e2a469c99c960113154ce64cb898307e24ce495296d924864acc7928f2b2036510c8fd95dfabbe3f22957d5cf2dae586ca0d56eb9306417cac396eaa47f057c1f8818f131a48fcb459017258e4f6cae3523f831e26344c3815f13120fc48ef815710ca21cc4cb858d2b9e0a4cb1a883727b6527c8798f3d202a512c969891f2036114491f9466a14b5bbc4c189892d9a087c1f890a5255e43dc1a0834525460bd417793650b223c3c4cf94270342451c4c58fdd130e159cab64f0f85ea4a8c2c8858d284e5074ab4818f130e263443c961b0b6e23f44cb892528ca0a4cb1a909f280a4efc96489812036019ca0052af90da261a852c989214a150c4c350a5ad9a4294ab49426a5ff37ac8a68e4aa14b5b344c1898924ce5bbc85292ff07e24acc228845b08ae111c9578bb713023c3c8498e19186e32bc10f969b131a31e40c792e72dda43840cc898b1c16267c7fe937d1ff6265c69a87210e2a288c6f593a9261623e447d90d91f92234ca2c530b989e2db4801969d20262c3c57b949b13060fc49598451168a41d483f96a7175e)) (q (ReplayFast.packedGroup 6 0x26143c3909d1302539c7c185dd2e495c1eb838984ae7f406c935520392e6262428785192e021e1ca6a909d1302539c85d9209115626147c189352e52267c340924524063f0c481898d2e4a026c04792690596428cb9ed0c706d64422b92c9852e2a5724a355715930a276cb8a911ea40748244c488ab130a3e0c7fd863d131a416c48994ad240614fcb9252039312263496587872a1623dc30f90550a864d427fdc9890f0e512ca24853f217a111c22d950b1ff63f22a73c9891156267c4c2897310e621f44328879132e0a4c897821300ce0a8c15385dd23ba3a84a618fc7280239b473289db131a5baca73883329f6262c9018ebf209649148f6573b862e0c34898573987ca0fd48b557179a0658248a850d7930a268486b9716a41f0d0c1648321063e483ab9bd6e1253a0b1416482a321515cd619089a0ae67262c942944cae634bec15b920921455c9ea1b8a2327e15cbe4c0904f27ea516c01d8e4d134159167369644ae5718fca375729a9aa267cb80850f0a325a7cb94972aae5b405482f5729930a25cc4c488ab2e523e044828935131a21e44cb82932e415ca64c488ab289642744c089732e4624ec4cb959d2e4226342fc85f52e515caeb80969f25ee1e1c28789732e565c8c4cb972d131a5cbc436887d10ca54dcb3d97272cf15cbe4b990bb13115cb64c282932e43262484e88ab2e422602b95d69f0a1e2614482898d2e5621e448f899705265c8484e8980ae573e044b9893511562622b94c8ab248a3f8c3c3898512e624f449d972310ca55b4ace89972a1653ecb94963500ce23dc1b5808f28022324b225729a15258d2a6ad4d511562622b93c15b20955c8e43c87a712714b7e1869678a9ab1774a6a5725930a512ca028f3f20365c1cb8fd01528d95c26b848988a9ab25cca6a893d11f224d4287971f2e025c944cb92df2e4620cc85e8988a5bf1edc47c8f8112e61e1c96f88f72a16512c79f946ea5bf22fc46092df1f915c964b989851f062634b929721213a2602b92c973127a23e4b918833217a2622b91c8f90f0e25cc47b88bf217a2622a6ad71f2e021e1c287897310ca53547cc9723217a2622b91c879132e2614149898d2e4242744c05721930a53dc0339706ae3f5c043c3897311fa5c7c49e887310ca53547cc96eaa9ab2194ab6950b29a95c7e4558988a6573c5499552dfa5be2622b8ed4012003033c800571b928e4422b8cc989217a5c26a02935108b63f22b80c9952e0227ac28789852e1221f443c89970526475484e8980ae132654b80850f2e115c5e0659400ae2b4054a005713a12252946ad9711a746423c93f8d24ae1f232c82a570984a6091c12e878d130a25cc2ee97091f0624f4a7d91f310825c144c69259131249ac2a1901b2da25002b84c8ab13115c064ca85190a1e5c044cb88792e115c361ac837cae173ccc79d946ea01b1e9c8065709930a25cc4c488ab1f0608641625707a802276c8e5570592065baa856c14321595c0e460877122115c064ca85190a1e58f44c256fd85525bf2b7fcf3d1f995bf615294d91fb63f1ab7dc98d11fa5152b7cc8fb1f9142764c488ab0a9e4272aaeceb32ab95bdeab68fcd11f224f28cfc97b233d5bd64ce826328c54abe957899ca703566c9c04fd59cca3f1aaecc21904be0b12b30d66113393fe67d78fb3251d5a3e4ce82692d1d3b669808f629efb513c7be94509dbb1ed449c4edf9dbe3b7485750b1a1621e044c14e7b843e0b12741c9652b153ba680a806720be15544c0519d930a472c8fd829f24b1456e4c1910328193ab6a318ead284159361f88f459e8a573a84fc15f2b8e165c79e90d29d7f262c4cf81a11d7e057c2ee94269d7f3afc436887910fa21cc43289831312150c4c5899f06b206844cb909f25460bd417982ef0b1a16544ca83f707ce40b4b26955322b648848ce910f11564d7c12d93d71dd23a0c73d916aa13f260c4c4854313160d640d089972602554ca25903b205a406c84f815721d2165cb3e8ed927a6434c4c08f3f0792506284fc21306813afe4c485431316267c1ac81a110da21e44cb887d10e6219475f90c52602554ca2593bf213e40ec81691f7130a406c7fc95d9231e26541f8884b0b3157664cb898100ce150c0ab90e90b2e59f4aec964f07e626541998eaf23aa071cada8e6727ed3fe64c48543218a265c7fc81571db243a27fcc21306814c0688788ab28413afe0af85dd284d3ba67748ebf220952263da8984accf08441798348a0d74f347e35135a93a526c89a9654a71b4e346d48deb271e36b49c3906b261236ac986914f133e3ff4b33937ca0d737ac835937d29123ff470d914d260237947fc4e4196562ca4afd9233131942b6a9096d9215944d659591351651590e9848de4a2572604830801326f1486657a80a315ed5b5e83f96a6ad133ae475b91d2aafb21b443c886510fa2494abe89972d12262481d85432036512cb6b92189db3265caec8321063e26242a1944b254659f42cb89950422463c0ae8ed904d209344c193bf213e0fcc4c2898123aa071c03395b522564fdcb2180111cce39040078e6b228e268476981a51faa0e9ca104ed9ac9e260c88191c2a4334a8cb3d82130682057cb3e899504ba165cb2789832c77440c8e156d79f565b5ab3ed3db1e7a573aaecd2a3068e0d240af81572bb15a264328873124a) (q (ReplayFast.packedGroup 6 0x5c5e6868d0f2e2e341288acd351fda344c69793b5132e5344a528ceb19d2356c9d18d2929a6538c3618fc8ad73098ca4890dcac530a0414693d6a103197492253c3933a098c9e15059a0b2578e1ac907eae13098ca3f552b82d647bab53c86b12c224e29f6cf6f24014dbe4c5865726dd3db69f78f6d27d955ceab9898aa0ff22ac887935ea58348f49609426a9ab06a4a6a5197930211741f39196a0f341e483190032d3a404c5e38be1271630c462393931fde527483a907f2d4e2ebc5e18bdd271230bc621939d27223fd46709493252641cc83d8bbf17b242146168c3f273e4e647f98cdd292a33647f893ad27664ec46288c4f26224a9caf29306ae330d64908536f8bda3df276cc2fb04ba518a7b3cf67131d4d0e438869927513d9e2f5909aa30f581c8c38996ae4b143c22894149ff752447fd910f2e4a4a8c1b691f2ae4b5c947fd8f67130e17849a1898f2a6a443c1618ed92d560e4cac09426a6875c942ee89869db30d049bb8ed89ecf443c7fd94911ece260c131825f133a47cc42589949ecf443c7b39343131954d6a9a8ed982be263a9a1d725130e4d0c2ee898ea687443c9a1815f031e1774a0e5343931226143da851108a250142df94149ecf262c4c38ffb2e4a3d9c0af9343283a0e5c86f85c1127a3b64a135343930e1774b924f67931e14644c7865728e13feeb9282bd058652444b1897112ea28b43fe89790ff2267c4ce898f04ba098c1b6910f02be495c7fd834106865074a13898b07263b3c4f38937228e2634ad98fdd120a3d9a85cd30d1b5d5c96a4882bd05865c944b1897112ea28b43fe89790ff2267c4ce898f04ba098c1b68367221e3fec4c59257217224dc8c98989131a479c86f50b99316263c4cf92092862428cad98199131a241485c83411d9e451c7ee8f67930626541f8930527b650249428f6727d942e64c1899502ae261c1f8930528124a14b268f67217220dc9f65257aafa261a7fdd10f131e267cb0291d3072e48244c3957d126d5c96a489725133a22b47fd898304be2654acac99d109647ca941c59307de4a0a7fdd725133a3fec4569491057a565428c87e50fe6495c9a193cf13164dbcb8c899ea68753ec4ce9343127e2634a959695130d5656b92899d115a524488482bd2b2a495c7fd97092bc653ec8f99081127e2104b145081ae4a26744568ffb29224204a7d959505860b0415e92572e124424af1952b2c5224ec4c38393133a22b443c886d10ca55b41a096b92d2e055c4ca9115130247549df8984ac5355a43ef911926862634b1490f3130d5c86ab68986ae135c944ce8ffb057a5244aca9257115a53ecad997092172261ab8ccffb115a06644c68ed9130d5c2615e94912e4a495c4ce8ffb115a4f3c4c5936f133e06644c689052212232cb84550b90fa21b41a05257933a22b492b94fb2a164824851970311f223ecb8c8986aa17542c1cb941aaa17267445694fb1ff624f449d952b0f6a2614a0d818f131a5a544c35595ae4a2674456959504be5ae44ca5595ae4a1a5cb4882bd133a22b4a48910924ae5654a8582c113125c8449e893f071e44fc88c844727f23c74a245721933a22b492b97212a155656904894724895c86456898723be265c9df89890a865c82a85c99d115a53ec4c6865d21460e3c904893d2a56261cb4ac8652dd53fee4c7851921355c9613189832e4a263c28c909aae4b098c4c1825d132a0fc4b928ffb2ad2098c4c1825d132a443c1b682491d3e524416082c32d2a261ca859595127e1fcc3d187ad24863c4c8765595930a262476c898d2a62496480d940f280a26e4aca4ed9a79e262cad989892ad223f448285ed21fa267ca2490bd08b64a1487a8fb522a95a56b9289851ff6098c4c1825d132a443c1b6949105860e5c0c7898d130e542c49e89352b0224143f987ad2d2a262a7d9c98307e25b22b92c26313062624228851104ba2654a4883f128113fee4c3826313063fec88793be9ff726247fd972504c6260c12e8995221e0d9c1b682491d3e0b041618985130e542c7d98ed9032a54b276cc9851db2562c4cb898d031e4964acb940e9f67261c4c2898907e2150c81d858d28965934b68946f203659f449e92c32395542e4c4898310f221b443e8865132e59ec1a083f10a86571cb3e944a9ff75c9412e8995221e0d9c15e90a3071e482449d893d0f62265c4c4898710da3afc439887d10ca59ec80f572584c644444c15245933e4914851536fa6de2672b9fcf63132d480ea9a815721353abe8e18eaf281543d67be90f528a1539e85d8f811269427643c87a712695ca64c4901b01225654a0254d586b242bab80c9730a1e1464b80878729aa5ca44c4909d11562604a7390bb126a480cb9f901b24d55cfe28785192e7e1e1c84e898129ce267cb928973131222ac7fd85190a1e26147c1909d13021e1c2fa86470bee542c47b91f31f664bdcb8494052e3e231c7bc849728025baca1592a10d46265cb1a825d27e2087cb9b91fd1cd63d964d993f69f671e1c4c28553217a231c7d98fc91eca1edc4cb80672c6a500412e942d286e087cb9c8e6b2e6d5c964b9898911565cfc7fd9209130a1e1c4cf898d20b6244ca5697251e7e542c47b970f217a16cc4648fb52096262c874818f22195c3e4c4898d25965c249a8970eae7f3f0c481898d2e7e5c964b989891156) (ReplayFast.packedGroup 6 0x514c0e154f3931243f42a18986a8a75efc32b898d032248d44c34e6193125f2c4ce82630fde4f0c91e910d2bc60e5c91a8986a4fb26249b1858d2b6e50128f8d7cb133a098c8f88725132e5f0c394899513121fd43fc87fb0fde5bd4887927d237240ac0e289811cc2152c22b83e32b7a12c43119452a4fb443c4c4910300824d8c4c0889b0a9643f4ade898d03325c8688790fd131a24d4a259193072e186ca3857cbaf96262445587f50ff21fec3f79721132a087c38f87291096265c47b927d2076261a93ec98924fa150c4c3527da4fa260480d82632f862624455944b29e65b6c17a836f2d462614a4684510b2250a4312898b27ae5f1614597c4a9e754d40ab91bea4fb406c131898911561174506898528965a8cb9c96daae435f2c131972124fa2624a79898108ae470c88188ab141a512caea969904361fe43fd87ef2e725b6c44e88a30b1953ce4c488ab2f965c8493e96990436098c3fc87fb0fde010481491c323ce56dcb6d84512896055ca9a8985130e3ba484f97b91f7a40548ba569984c62624b518985269611449f08980a4fb262445591e728095c864c488ab203650142a18986af97262445587f50ff21fbcbe5901b23e653ec8849449280a431c7d08f371f9a5c8449f92092b662524851927d2d322602be5c98911561fd43fc87fb0fde47cc951884b132a097c10d97cb2db6479c4c3944b280a5ce44c080412386030ca79902b277e072c4cb8f632a5e5e4ab9cc98702ae479ca9a88ab08ae46f48e19103213e2194bdc8fbd032a5ce2be5c84723e55b6e1a096ab126a0e6c1cc941d03865b6c16757c9ad5624d2be3c5dd2c913f7e1458fdeaf8b07447ef57c384fe0a8c16754b7a96e180a731c98b1a3e3474ad681e903de3f2c84a8e62af8324ec4a39470acaf267c3369656af7f17ac34b57bd9f523ed42c957bba18e4a8c47194209dcb3b9490f552984b20a74a944f139e26261abdcc9351f7624eabdbc93b145224f2bdad10307ea260abd9d5350bce5072bd8ccf32746344c69457afa5462394a315175930a02440ca91caa3b319748ec5601ac02263a9abd35722e955360d0954cab6f406c24f95b6af5b25e449a540d8bce1a5a730d1c31cc25032a1ac99d04d250d2bd5c36702d650a2bd4d59d09ce50029add35b130555064c68c77235e5502bd3c9850f665df2bd2c5f71f915e26bc48982acdf0684b37898aae9b262c7cb974caf2b263487997952c455e8e3c094910f0e2654148978ea2db45b42c48f3f28315e863c091f29f7f3f047df9454adb7548cb6d579f933e3b241bf9104af3b263432b85ed257e5e6e7e19472a54321dc9505799931640fc929911d0b293ef682f8fbd28315e5e1d38348ac4358844ce57959f1e51caac8c99d106a5642bc9c98504320a5c1678fd528055e4610c825f052e0b127eacec11d663f52bc7c20f058951c634b94712a6a070abc6c543286d53b68f887250e4253b2bc5c98304c64d6abc4c03f23853ba6ace8293052e44044cb561f80ce260480a961f1dd243cca35578792e62594966899eaf0b06d4a9a96912095548e0da9535213651a45109522ace31174228967113015a664c4854b2d315e0eb5a92f2adbf5c9c4ca570d84c65c32b9ac31f2e695e06bc0929d04965b7abc0c2c9058a095c934577f930e15148d2577d88365052bbdc50f0d2d50d64ce82fb23d13ac68a391051d6250d2bbcc25d04c626541f88982ad5f5abc8a389f3068d3c464cf91071466517abbbc98f04c6573c8aa855b2eee5234bba5777ab9e163442193db2eee51bc7a28f10aeef3ee47dd945eaeeb443ca025773a206098c9af915b1d6a482a9f9d3f3142250b2bb8c7ab2d055dbe7f190a8aedb25e484d576b9a0a58246815755aeaa2632bb4d28513164adc929913caecf1e8c47d8938aecb39b48f650cd931a3e5c4819622a54b159c2b28987254a46a482f94191f464332bb1c71b27e15d86342956928355d7e32e8657133e4f0c4c5575d933e233c3e7888d28bd4d368db934d07c24f4c4c15451916a55a497994511f6a588c48f89192de14cce4c6890526655d6e8c59759920623f4b5990daaeaf49647e3898d019e5d5647e865d22855d4e4ce824929815d462c695350bd65072ba7c35726bd4dc69b8825126bd5d3646490daae973f1494f5747ae8e262aba4c9832386502c0509120ae8f121c9795745931a43cc9919473143e519a87cc41321f15d0e879946ca38b4714a0d574182ae5072b87c985239647ec98b829f1fa95ce64c3961121f150de020956b2a59449e9209126a3fb470ca96c03f1fef440c2c65499a30e5262a72d4e5133953a6a74899cab975674ae55309a6123fda809d01317915a768098bc6a007400cb4e501995ea2bdcaf29019131543b60b294069e27154c4c452e3842e4b8ab0fd61f130d57c6ab495f0abb70f8caed50f9a1f22612b17c7812c5d527ea4f8986ab2f54d4acb551faa3e261aa6dd4db130d496e92d899c9e3b4c944c454d5a9aa267ab92d725130953ce95194f2ae075c0c4ce53a98a9a4ea28cfd19f131d59d6b3a8984ac9f0fc4b274fd382b23f4a9b1c04b26c556e61f195b8ac2358444c35613ac262672a99c6212a65537ea6f8986a9df53bc4c351a5a34a261a9a1c54d2685561ea9a9586ab8357044c2513fa5964ad294dd29b1f8d475667586c319d1)))) (q (q (ReplayFast.packedGroup 6 0x546c4c45187a30e2654b03928b132d59462a888af2809400e5b69002abf326242a190dea10f5b144c4951b186e2f648448c2f188645949cc8ff319ba525466c8ff1275a454c9d990872bf14a2e945965113015d66af492dcaee700cc4d0572193121144a02527da5fe4df2ab7c7bd2ade57baa98c2f321c60864a1183a7058d5ce64329020aeef5ddc4c352fd88a2406c8e58e619cc25c7a810c90312715b56933968b2daa261abcac98b1f2a3e642ad979521e9589e7aa8f5b2c4d4cc64c4853b266147c610f8213132e106c93c51979302152c8cb4e51931a17b49919142a3c315842ec8596a0c3418400a9378af830a4cb83555d89962632730c59f130d5dde963859f2ba13ea64c5898d0bda51542d390f3231643647d48590a7cf033492c90a906ae508aae8d3db2ba157ce5f49388ac1333f468a8d171a06582467b4ff798864592b13c983246e589ab09c0d724d23f1c8c2c35721455a9eab482972d4e267c8c28199019e42ccac9929c9f67260c3bf8fb2aa9f241447d954ea53321242f08543218557d62399236a38322d42ab91c09e1f1a9478757c9adfa0b22a8bc4130aaa417abbec9850f7a5df2764cec91d8e3ff49be95171c95573682f8f3528d55b166ab821f1aa959fe4c796b528d13c2643992dcac1f261c2a18fbd25b93926167926d1d1a4c6484a81d11c915ae6ab493cf220d5f2ebe5899f13121f8c3fc87fb0fde5ae488788ab116a2674b7a82632f5e41fc863960f1e1259fc17989950e325b1493d946111fa55a44c681c3284e063c34186690cce4ba44c389852352150c1f0858cad8b0bcc4ca872905de087ca8983452d8a261c81189392ebe26344a589e7284e177434b4f2faad2509a784c9891156267445a82f323ca479c87495c7132a3c24b458f431de24d74a468719278246dca2e8f2f28c1583e83f90c7221e22ac4ce97af116a267c87b891f220e49ec7a68899043e0bcc17789952a260d148f395c721d2261c9ae948d130a5054a2e8f2f2c1d5ae6be5899f0ff21fbcb5c95cd2f92087cafa96ab0fde1fe4be5899f2b9a57d44c49299130e150ca25903b2a6a584c79e956d1f563fdcaf955f5927e24d447e819113195f263f787f92f96267cae6898725321ca44368995126a097cbe483972be9573694c97cb133e26243fc87fb0fde261c2a1944b2ebe5734394886d132a24fcb4597c911f23cfcaf455cd8ff61fe494c898713125d7ca9a903b2036150ca2596b92f96267c3f187f50fde087cae6941b2ad2584cb0d893f126a479490488f9279e5b6c87c96971316265c4c0950f0c4a188c9f3977727a5584ea9a901b131243a42cb961322063982ae6c98713125d7c0aa815d2a6a40ec80d8543289606d434b865d0cc626344c592cb2b9a43dc43288790692265caae893b2f82482488491e1256a098c72891f1132a4f4c8108981237a3ba416780c725f955764cb898713125d7c0da903b2036150ca2582912aba26748bd9595213e2654b23916caabb0a444c4944b2596406c13182cf2aba47c49e989812e72460cb7a834f2a6147c6a9a967d23e15736a9a89872076406c4c48543289624fc49a958725de23e44a390c12db643e488491cb132e2604ae6967d27a55d7ea0e81c30bba5d7ab5cc9890fea4a8c8bd96b905e62652bafd5690d2d5f264c4903b0a8617849b195f2ad73262495197cb133e5ae494c87f90ff61fbc8f897c9130e40ec2a1975f2036512c0c881952a5e26348de942924fa2602be4d2a323e2568c4c6975f13ce261c9529426aebf50749528986a53326243fa929925460bd48bd52998ff21fbc94c8995043e1ca4baf81572f914a664c487f90fde097c10d804b130e40ec2a19367253226144c08ee92052055cb558341126a0e6c8cc96d122e94a6680d8457253157ce80d858d2d72398293ed6c50e3e087c4cb8291059e4f344c487f50ff218242f6898b27ae074489d899d109647caa79c5e120bd50d6931898aadb7405420d8417218245d44c0561384c6097c4ce884b132957364c485430b1a47ccbbc95cc9cc3127c8e1575f8e3e1ca44cb81572d515f2e3fc87fb0fde5f2c4ce975f1cc2584c10f82f52db5584e730975f2f9626743fc87fb0fde1ca44ca9613286a443c1ac94f3131539860ab975faf96267413189890ff21fec3f7821f2ebe3984a9a91e7130e49f44ca871f0e561c64ae789970ab615842b395f32f8655b40cc9721263e5dca93ec99d2d1e443cbba953b21fa49f44c681992eb2165c88195b6aeb33eacab697209cc3398410f97cb133a1fe43fd87ef2db60bccbac8994adb7267413196f5221e5b6abacd7cb133a098c10f871f132e5f0c38c872b13125d7cbac910f20fe431c9518989130e150c8b797730bba509c0cc95f32a995dce2a1899d218649bc2c6977313015d664c489870a86437c952898d0332509abafd7cb133a098c4c4898b06b2578c8f49661254626548f8923d130e4a9695189892076150c2ee948d0b1947c64c49267130e523481d4e61af96267439489951cc254d419f966106b247c44c54e618e621c74be5899d04c626243fc87fb0fde39844c594f3221e5ebc45a907f218e4a944c685ed2ebe509cab4954d2eb255ccaa196f128aa4b14885575faebe5efa952c199284e070c4c397bf0bd6063c2a1916f0cc226149528594a9e753cc4c68199284e) (ReplayFast.packedGroup 6 0x5c04705937d2fa2267428c8da90a0e145c24c904b229e48bc22b898108b6111c80d91db230251bcb8397a91e8e0a4c99e92fb2f9a34d488788b51f864614895938517822f7caf997dd18864e749c88ff52fae5cc44c58c4f2ab645949bf9399210a3fccbf297d9187e33f49d9905d275a3fc4bf18cf91a2e45349db9311275e4e9488a8fed1a265c5c6978d2b2e224ed4bea927520d23e946d68d1f29a6538c98486ef0de63f248ea8dab22a24c34bf0966b1a0a1ad442486dca29b556c983952110623f427d2cfed1a265c5c69497111a4a5f549d090692fc236b49868dab26113f4686c8598ae6326741ac97309e73261c2f3897720364a5c97485432f265ea4a3795bd12723cec7e195e8afa3263c4bb899f2f9e263432e97d120955f3e223845b131e5f3c917897710d6115c4c084512036261c2f3909b2096126424885190a2e141c79c9707202a476cae6860b0aa246d4b7b9255298e265279cc663131619743339079130e179c4ed897710d6116c223959d267a4becbe6860b116a23ec4a3894d230251bc7e49439081a3f8494e816328ee4dd435f86c1134548be4c78977249217ac825520593020114902922f27ea072c9344fa19f422654b938f6d0d661ab435a86fb0de23f344d18f351e7213247e84fa19f423e947b65309a6124534b2157d18bce261a83cc451203641e414b91cb130e405443791e2a0f3114480d886b20f2472c80a91e2a0f341e4be89063133e06644c681a1131617b4ab4845b088e56744c390210c161544b6397052a9e3f2494288d722a940864359021202a478a810d7d120f2418c4cf90212b3a06644c681a1131617b4228845b088e406c8fd96a71232437a810d0792fa2418c4cf8199131a06844c585ed10d655a4228845b088e406c8068fc921ea4a147f091551f6a40848e5901523c540864c6845120365674147933d2042182c45a8fcd1cc23cec8fd900128e5418e435901b12c2418c4c690232bba478a831d07910d65f44228901b032e418c8e5901523c5418e4c589612ad2116c223933d25f61824aa795419f924a14aa05079afa2263c92489772096179c4c34ff7afba3fda8f1d1e3130d550646992f2a10f164424996e2a3c717848f15187a30e421aa8dd51b2a815b16b62918716da546c83c5717a30e5c5ab6bcb6d2dad4456b629187222953468c396c529a15266a8d96c529314c3ea8d8b6d230e4c3a88bd51b16da445a9c2cb6d27094dfe5b6937ea0fb2db483e507396da41ca9cad187272945468c39150a1075b148414feda30e3fb2a4bd6c5292d4c1e5b693069fdf461c7f75311aa364c429c1d3832a36418a832d51b27064192bf2d51b18595f8e8c38cd8afc35b146ac5013a0262f82801d003175d5f7e8098be2afbb546c61757dbaa3630c2becd18719b95f5e8c38ce0afab5b146ad5275ad8a3572be9d00317595b96887944aafa35f444bb941aafa35f44b72898710de5f4c4c3901524ea5ecc84d91e503855f4e4c3886f202a482449e860b0bc2417ab72c45120365b9414b91caadcb5f44228901b2f9a56748e553699a2233ccaa6cd2f2a9949d6a78941aa9bf04440898fcaa23f443cafc57cda41221ac49c5659acb24d7a8c2c99f051e461494e555d96565434aae55dfa04623ecaef898ca40b26047359204a33f5c048cf5793a02a4ba2be8c45120365f4414b979310d6472c0e1901523c95e4ea0d89772f255d967ea9764af275e4cbe882972836115c4c0845120365f344ce911f202a476c4c3853f0c16179c8cf94f509322654a01909929be49d44c6511fafa20a5c228901b23955f36bc997d1052e21aca0d84571302114480d97cd202a476c4c385510a7e179c825909b223e4da4b72898d2d6a43cc8c892552f07531c4ca56e5933e0a5ca0180cd2c265cdc1a78339073d4da614b94030bce14fc2a8865d236a2634a639369019a26548549255058a4b6485e57cdafa20a5c228901b23955f3e4b5899d11565c0c7e487a711f65f3abe8d41b203621acbe881c32f9a5674ae491e4af9b25dc22b898108a2116c223901b127224d4887860b0c1222ac8ed899d239647ec141828f2f9a584c4cf9731131a431c1ac83572d6a262cb7292f2afa3506c43597d12b3a406cae492e8afa325dc22b898108a2116c223901b127224d4887860b0c1222ac8ed899d2fa212448e591fb05060a3cbe6899f2c262634b9890c706b25e0ab09c99f019a584a8c2d26923095f464bb8f66ae635cc49af57cd91f6564cbab56cfad9e472abc9c7b12836114480d97932f9a0a5c0e1886b239640548f257cf90d624fabe6c4571302114480d886b2f5a4f74887860b23b6070c8e582c1067e518abc9d41b0a3246844c35699ae063f22b51d5352b95514e85e90deaf633c4ca2554959302073408993f4a94b5b1467e8cf91a2e34b49da8e45294a52546ad976b2f615cee109973aa40f0d6481f53fda7fa481c105958c9cf339e47e557bfab2a1df44ce51cd8efa473276aced51741550e679954d9a1a5c4eb629712a2df43944c455b784ba52449f855d39f6e574ab35d1632cd55c4e6959712a5174a1c94e9276a50f0a9c9435655a55259544c5569d930e44e4509946ea01f403c4c55607a1e61ae4b3b4f2f8d0e3cba9c1d01317d24e0a809d00320262eb4b03898b2d3a54545db5607a006404c9538bacaa37)) (q (ReplayFast.packedGroup 6 0x5be64c796f925ea261a979c98f218e0d64b5a92f32cfd5be64c796f9221e22ac45a9205130e182cb48947f25fb09744ca94910bba5de4a6d88370b323edcb9350ad97a242b45e75205a40a5be4455898f130e4bd443c898d221e114480d979327cf47ec8e580d7051e4f9a916c98b0cae50aa85dcaf509062bda922cf1329993b167608ec52489413e1ac91e8adf3261c43c898f2f265be2a5fc0c9297d5be6b7c898708a2406c8e5959d10f2263c2a185dd29995f464ca93432fa15446871825d04325442a17d10506aa3f2aa18d0e304ba50c4b1951859fe25f8abe8d3db2fa23f32b7cc451240a111c22d898f2df225944bc84572036261c43c979323093e2e0a089a0a30b263c8c2898ca8630e9419682cca5eb177497a5185a3f6035c06690a9018e034443c898123965cdcb1a959d253a087c10c821d041a0ae449b8fe106ae26549048fc9230a50c47c581ad285e268434e8543209e45fc2ee964cadf3263c4c388791dd25e7a902c98f08b6111c4cf8965240a5be44ce5205a40a22d4305898f133e259422d844720364ac485d922d11fa4034811865d0932125c28c92fb1f92577497e94c722fa3f344ca88cf1ff246ec7d39726a177182c4c789872176177486250bb931e443c455898d2562114480d947f0492095492c979323f54bce24892f2a56321e44c35205931e267c4b292051f065e7e228901b2f26472a902c879130d5be64559703ae065be4bdb544d916a1824aa793011316431c2b3933709265132a66d6a5126d3f9e4c6898b0bda116c17a82f3132a4d0cbca854307e24334ae854ed818e47ea8edd55d1651553e1ac9300ad2321e44c3522f931623ecaa05079a0f248bca97898f12ee41e4917898710de54bc4c785e70326263414b84571302114480d909b2096126424b85192d2219744cf94532a9e182c8ed940129da267445794db1fce5334416899528ae011490290c7292a5e7ca6f54eda21e261c43785e729da5ad417a942106fa239445788a52b6e3ebca6d554f930e179c437854323c751bc31d944aa8a7261c94b8543107a20c4a6d522fa45e514c8f1954f02ae3cbaaa7c86b20f248bc0c7898d2a9e22d4305901b088e116c22884571302261ca2991e312de2674493860912325154a6d8961133e443c958899512ee20bca3792c7217643140ab92af2602509ca4890c728a2513c24995d32e4d4ac6958899ca177055c91e545592c2267c4bb953511423cbc91e92c128aa588c2da90bb24f342cc7c6927900ce0a4ca00554fa3c648bca29896f12c2267c4bb897520f2261c0c7898d10d6115c22d84472036553c86a8fc90a865a9449b959d1fc2267487e944b20be262c2fc90152f521bf40d08359247a40fc8f68133026a04dc0908e710906399490293f5257250848f480b31d3a3b4482894a10169435648287a7126d553e4c69535284e3cbc91e898b0bda437c2a885b3219a5baca2a954f217750ac7e45453a0f248bc4c3818f131a21ac22d8447201a3f24a29899d217622ac3b8903329f620e4b82545388b6111c83c886b245e063c4c6900d1f92478ca299491246e1dc43b58995263a443c7c190d4a8a7514c83c922f031e478c223845b10d626348068fc92626115c80d8f392e2a182c30488ab116a5d9482f946f29b6431c1ac863f2e6624e47d88fab0dee2292b8ac98710d63e0c49a97b71ec654f4b8a863f1e2642f4a3590152f521bdc37d9205132a20bc359942c9e73116c223886b201a3f2479c860b0c1222ac45a976529b60d64a154f3990d6261cbdb85432d4950ae4c5928511ae4bcabe8c6b32e4d514e83c922f031e478c223845b10d626348068fc92626261ca9a85e7284e48f4ab4898b0bda4a1497990c711ae514c17a9300a8a754f4a295313930e2634435899f11fa562c30488b52c5a055cb42562d933e588c467962ca3c741e49178987031e263443592990a8617848f1899528de405c96395e926264a5c2ca898b093a5f444b0896f133e26740d0835904ba41fc8f5944b2aa6191cacc89370df650aabe8c86b20660974be89023126a267c1ac907eafa356743d894c6a45f263c4bb886b08ae114422d8447203648bcbe88f39131a40347e489870bce426c8258499092e124428c85170a0e5c044ce96b52f9e5d94bdb863d0c7e5ec4a3590151f415d964ce82f526013e864bb886b1f0624d4bdb953d2e2a50049048fa0af9f179cbe74fa18cae196432e96b5240a428c4ca82a30e423e84951884523d20954bb290a8af9f116c223886b12ee40347e497cf221e182c455858d29d6267495189952d6a0974a1157cf8cba25dcbdb953d2e2a48242a6853b213257a47e696b50b1e3edc7da90a3055e50e2b8ad7b70c7a512a79cc98f12ee21ac83c84512036261c2f3904b1e72190432192fb2e293ce683c886b131e276c4bb89870bce426c24b8f392fa25c0428385190922126482597cf245e114422d8447203631e495e86050c16154429f8f832f6e4274b8a92091f863f2482d8f47217a2454a5e94b90cfa19dc46b9191289a3edc9e08fab287222941578f4b0fa946464ce835923220bd492a91e904ba265295eccad20f230dc5f48451168a5434a4e90752dae400c4c78977130e179c84d849115ee126c587900920e641ec5e297df27165f6c623938327263fbc43589db092e386495e97cf259e) (q (ReplayFast.packedGroup 6 0x3fccbec8cfd20ba150c43c914f1b523ccc7c98f972cda240c8be94db126e1bdc37e86fb1a6a5294bf18ff12a362efc5d4907b174241cc2bd857d200a3db4895821925153cce6d48c77186e4e0c4c691af20264e2cbed8c47272657e4628916727224e547fa97d72176526c83a96d720062f0c5ee93892fba310c8b293991fe65f6467e905d269226743b88fe1229e3ccc86982192516507c74b912b118e3de4756907d270a3f346758bbf22a64d0c67b951b2622341468b8d111fe24ebc69797e3274a3914679954caa7b26744b990312a7a434a819d04d131a26744c789732f6e54f44828fc90ee240cc9a490d2a5631774773504d933a063c4c789870bba3b9a9eed6f908b6111c80d93dd031e26344c3887921aa3f24826899f11fa562c9588963126e531c4ca92370a864d24b4c934307e23e5c963917d2daa547ca6d971f08221bd437d86f72d0a1764bd4943f27e6519444386b5098a268a826c18f131a261c43c90d50a8657e44c5904d247a54d4b4594cd258e56743d894c72d3141364c38879031e2634b0985dd209a531ca98505b8aa24334b754ead9656400459453dda7ba261aa18c98f12f24442aa6d7172e25550e6889542a7bb4f74a9a898f10f24bd477385432a9a3a0c86a9431133e21e4a9a854328de169c4c7845b088e3f249b78ead2d31553643c898f131a55344cf92b11f0555364c685432df2512c43c93dd2a6a263cbc98ee71c16584c83c8cad2126386422b845108b6111c80d954d259e4df497f905b1fc6534c3d3893712025c1c904914f08a22d144c6950d293a41d4b6b9003259630dc9c189db18f254d42a1946f2f2636a45f492f508ae260480d8293051e34d4b2a8e67176e59345e189951a0a5f7c12e821925164e2c163912b2fb60ab4155937b188e41cc9c9907b1fde2efc5ef95f32fba310c9ce93911fea5f5ca4994952db250bca9181a90936313c5879385230d5256a9a964d132a263496581cd292a46e44c5803d03524a1a733c2931a6a30dca86813925222e7c733929ca0b73864a9a8ee71c16424caa692cf26fa4bfc5a2898d10f2263cb098da925ea32b47e48fe12176416cb83542f931a51dc0a19339285d4a1e0e68fe5131a54d4a379209250e51dc8dc8e85028a5dca82dd14f131a5434a4e90752dae400ca9a854328de512c79f92cb186e4e0c63c8be913025674149929d126e34d489592091f864dec82d9073122641eca568bc520aa5f7c953938b20ce5f6c5e08c4717be57cc9c997dd1fde310c9ce93911fea5f5c7338bb72c9a4e9c4ca8d05210a097410c94932fca30fc9cf93991fe65f6467e8d15276e5254b6c915326224ec49d68ff12fc633e4a6893a5275e445c6278b0f06b25982a4ac9951fca073499b80472371399e5f4949d20ea5b5c801912b26f641cc83d8bc52fbe4e2cbed8c4720ce2f045ef95f32fba310c9ce93911fea5f5c9c193931fde453ca9a8981027604f482380111cce5254b6c914717b253548428c4f2fca459461f939927663fcc9d697d91fe233f4bf1905d19f2345c9db94d1274a4ebc9889307161e098c06154959fca525494389949d5b09748274ee7931e25ccb80909aaa9b263c4b297b7129e412ab6ccbcf03065b62a68d4d11fda5dac689954cadb32f445e796d902fa050ca1753dd88b6111c4c393dd131e177443c9613209a531ca98c54310f243544ca9699268621e47cb94daa09b150c43c959d299950c6a25864928dd4dbe4c5936f0aa243f29b7c98b26de195c2f690ccac271ec4bd653dd931e261c43c9793131e4f744b2897312f2261cb7c90792036584aa88c2132d6158ce0a28f8aa1c74214bf25613933e26344ed898f25ea21e42a185dd289651bc9659613132a438c12e82192c665444a18904d059a508c1d88ecf28ee050c8825511ac6609744cf898d13b6567449b95112a624824a3b8ecf1dcd584e965898f25d24d0c94397a9126d4a1e1f8946f1e7e3f0c9ed85991fa240b44c58359035241229eec98d131e261c43c8ee91f053b9e0a1817d1dce50ba7c1c45120365e4cb835699932a3f2491b8f32acff40248394f33932a0fc4be893498a764d229b7c98b26de43f42f68f33245a3f32b7cc45108b6111c80d96f92cfe267445596992e06267c4c388791f064b9cb3790e121aa2632b81c99d12be5c0ab4cc99d115654d48f3815723be49744c395cb2b0e2654b4c893727ba47ec8e58219133e0a3c94392592d4a26327c1d67f133a22ac43c89731f065e7ab4cc99d12be4274b4c567fadf259fc95182f3132a0fc4933941d25ea261ab3fd6f908a2406cb3f953523ce055c8ef946f130e561c8fd91cb051e584c88788ab1d5a263480b85a72a06265412e947ea677262c4c688fd26753ab67569258ac270a3c8ef95352b9624dc95892092c265a944c65613933e0664b09567facfe5072958d59d1f0628e449b567fadf259fc30488b52562267cb48910d1316261c9f3898d0cae43344c5898d0cae114422d901b2f2643648fd96dd21e94f9e455910f08a2406cbc993e6a56359fc45a88ab0c12182c88796f908b6111c9588987245e5bb4a3f92fd131948be4b2898b0cc648bcb919540acff5be4b3f899f130e48144c6910d2bf2262a902c99f2df206640e1567f92ca261c43c8ee92f3d5be6b7c899d1156263c4b996911f06114480d97932395) (ReplayFast.packedGroup 6 0x125c32e96b5133e0a4ca008ec528a65abe4c5964521520bd482750aba962263c83c899708a2115c80d85dd2156267c8a2c965228942ae4c792f50bba50c49f2854304265aaca3785a72156405c186930f2a220a4c4c080672d5e531ca009737132a39b473593db2a06166495d92ab28f152c64c68457130241e44cb806708a2406c1499706a61f5de4b27566b931a510c9b5569da1e65a72b2dc96d2cb5510e0b18fc6af274f0493d518798a2461ab1bc9872a6a58dcb4556f9933e258cabb5079a0f25be414b901b08a206548e59015130e5e4c43c91e4af275be483c9793032a5072bc9d01b08a25be414b9079032a472c4c388792f2542167f897e319f24e32bf2d7e517d2421285ecfcd217a510a950c55125414aee09d811125754e367f68d132e2e5c4e6979712a0c341844c057139c8a5c4a848d5071c955c469c1901327165f6c62393931fde526c83a96d720062f0c5ee93892fba310c9ce93911fea5f5ca498ba9177e2f6484297e5187e4e7c9cc8ff32fb2582467c8d111a5e3914804907320ce454c98893af274a3fb4b8b8d2b2e224244bea9275271a5f84b359151261e52c4895976f1f9158de5099418aabb55747e45541aa82262abcfc2f3133941e64c3898f2df20a5c83c88792f3d41e6b7c898f20f2267c4b28193131a261c32e85dd209541e683c96f9131e261c95192f5133a58dc8185079930e5be414b898f10f241e4bcf524b9a4a4e869d097e0a0f321e4b7c8193072e263483c860b0c1222ac45a924aa0f341e42a1944aa0f35be40c9898d072e0e6c43c829720f2263c30285ed0bea262cb1885dd286251bc9ee92c32f0e531ca818994ac6321e44c7899d12e64f74a9a9631068e26541918787206253eca9b9539107e21e4b8290f3287e1bd449f53dda3c6412ab7cc4571302114422d844720365be49ee860b0c1222ac45a899d2486063c4c6898725fa267c47e919b25460bd417990c5132a54d41f896850b224334b7d9623228652047db8f89246e5c9a8cdc18f131a267c47e8987116a466c7f3898b0cda4cec46896229fcf22ac88796f5131a267c47e898710f2267445a947f2602524412e90c7132a5de4b778fe72daa509cb4297d123124334b7d91431f923e643d392790b6a540ab6ad535202e5b52be8c98d284e5a148c490cd1f325f427f3c995131a267c47e81571e665a148c490cd22863e6441b97d12e4e3f247d78f8928bd466e0c7898d133e23f44c388791156267445a910f12ca5d5432e946326025c8c94a92fb25925becb11949104ba3f24a0085a52eba57b47fc8fa7132a40543e8972720be0f7c8cd52fdadf2490c4c3818f27ba22ac4ce86090c16116c97e92f5218a54d4a13923d2ad23f9a97ec18f130e263443c88ab133a22d4887954f25fa48bcb8e900d120a5ddc4ca825d28c55dde4c58987031e26341f897771f525a2c797571d915626740c789872a9e443c45a898d10f24bf4917898b250a5c744ca825d28c55c76455899d2a9e262c0c7898d116a0fc49809777218e5a2c8aa9426a45f263445a81572602509c8639569219a55ca97ec987133a4bf4a315243930e4f74455899d2486263c4cf89650c12182c88796f908a2116c223901b10f24bd4917947f2922092412a825d2e463f242ee97932ef2412cb8e92490cba276c7c1903328de4a7490488f902c651dc2d197d0ae4723ecb915243a486261a93ed27d259d490e921898b131e4f7445a86090bba48b44c68657219a51a486c84912dc548b683c8e1927ba22ac705899d2126111c22d9243131e182491792cf26fa4bfc2ee94311b5221e497a898b254e4aa46278cad186e22d4305910f2df2114422b922d1fc6534c9258c7917d25f4c5a2950d293a41d4b6b8ba9178a5f7c9c597db188e4e0c8b3939b1fde276c8a788ab133a443cb7a8b0f201241cc8338bc117be57ccbee8c4322ca4e5c7fa97d7209a34d49cc8ff32fb233f482e94a52fc63fc49d693b3187e5f94842937f225642a4a31524b931e17744ce92fd25e6508a96ad3992cde5262798c1d31f9548b69ee8c372df22fa49218451131e21e497485dd0c16276c83c8e191156382c4ce9093088e116c304922f259e4df497f94312f264bd445a910f1f9248b463c8da9229e2674b7a8f3104ba518a798ccad13164a9cbe98b452a1a527483a96d717522f14bef938b2fb6311c9c18c4f22ce4e6c7f792a9161e4024839906717822f7caf997dd188645949cb8ff52fae4e647f997d919fa41747e48411131e17744ca8d0307e248dc79892d51a6a526468f924b0dde1bccb998f7927e548b691694daa487490c4c3571d931a259447e975525f65c72921d3dd115626744c792f52e053cc64c7850728d23cc4921553da73259be7f997d8a0674bec7c152d585264b52aa1c9951a064bb4aa1504d9302019c14992d4aedb1464bb65703915626741ac9300af0f0bd4bc353ddadf2386483c8451168a115c22d844727ba26747049703133e424c967937d25fe41344c69033130e21e486a8fc92cde1dc4afc93490a86262ca25953d21763ccc5db9395161e127c91e909f258e5a2a799c157284d42ee4b88f62a72b31dc61b938317d226344c391af20264e2cbed8c47272657e4628916727224e544ce8771269254f46578ff52fae42eca4d90752dae400c5e18bdd27125f7462191652732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114422d84472036411c94c85430bc22654aef970723962634afc946f202e22d49639758abbf26040e385e10a8621b4033959d053a24e449a95df221e22d44cf96492b825e74ada92591cd626349fb9739008e56fabcecfe106ae09347e4942312024a8c96e564990da24d445a85e10a86063c4c694db2e7220c496e5047aaf63a5ca3c90ab208e055c22b898120f2265c033901b08a25c1c4c69401284e179cb2484970a32263432b85e70bda58d4964979d28e6167c2a195e92bf222d47e85047a0f20a4c4cb557ba8f2115c4c09079132e019c228845b203655ecb839401131a17b4afc88b5208e23f433696232dba23442b392850c71411ea3c90ab2af6411c74b899f2036114422b898120f2265c03391cb2e0e2634afc85432daa54d4862944d21ee2194b29960b13295136a9a88b52d16536c963944cadab41e44cb94272cae4bd4b6a90f727c955ee83c8293132d577e8118939131a577c0c791faacaf509c0e185dd0a32063cb24898ca08f3a5ca3c90ab08ae260483c899700ce114422d84472036055ca1381c3031e263432b9047133e0a4ca0096dd1f92234cb2b957729b255ea823c98d02ae115c83c899708a2406cb5e85190bba5922b5ec2f51302019cb1a829304260954b5e9401068639ac8bf8321208e00eca5f4e97a15655f474b897512ee5322a5fd401297e26041649737055639ac86b8031208d5326b6a8157284d3a5e80d845708b6114483c8997215651e474b85432afa260403396d529925f04149898d239617b4a25910f116a2464bbb899504ba0bcca3156d58a86115c4c09079132e019c228901b2c6a5f04149825d2ef226348e589952daa3feca134e979302019c0ab942712f21a343438965133e5f04149821325be5444b9b94012c725974a638e971cda5b744ca9769260959aeb8396a513195d9e47d893aab97150cae5899f21ce5d9c7e48fe12cd65c1c4c688fd2b1622d48b994272a6a5a2ca6d88cf24f64f04775cfa721d145ce28c85dd2cb5572e2a195cb284e506ca9a818f218a2634aa794e1ad4a24f2ae5c5430a32177497a86972a9e52c449a81b72b9553262a1957d12f2258c5169427133e54d41ac90c52602509ca9a941b031e53344c6566bab3a0a1c14e8939204648244c6818f2cd53b0676096451f8d4766a108e9f23d152c6b76898d2d6a4c048f15479a156262c22b898120f2265c033845108b6111c80d97c10526472c4c6947923ae2654a5892990a860fc410991dd27fe487c0e991d9284e54d4b6a92672b9e43147ce925710ca3afc7d59599069223f4b7594c929c2544c88790e72f7649ea8ecc1b725ea4f92a58c457130241e4a3c901b08a242ac79989972cf652c403382932f8226348e59401036e25dc8ec8519132e0a4c4c5806704264bd48b993ff243e0d2c09181171dd63cc2a3cc457130241e44cb80672036114485597c1131a0a4c8e5940121ee51e42a18ffb284e54d4b459017258e540c4ca825d038e083c16793fb1cea394c7468995038e54d4862951d02ba0554bb94ffb8a861774a379017258e540c4ca825d2c7a14644bc86972d6a41fc8f15479a1563ccc22b898120f2265c85594b100ce406c22897c1131a0a4c8e59401036e51e44bb91d90a32406c2289079132e115c4c080672f823fec4c651d98d2e4764b5a96af133d3fee4c5830d061e494c8b9547993164b7ca8892f524a645cca3c8ffb133d45ce1098293280258d495d8eab059209544cf8ec11faa45ccbab54b1aa6a1774a1350ab930e42ac83c899729620a844c784571302019c228901b248a475c4ca85430bba50c4ae790c30ab64f6c99694692e0e5004bce92c90a3258d2996d32d0cae186c4c696e503260e7aa18c98f0bba265c4c094312cf259d40c9898d12ee4492b3cc997054244c64cb898100ce084c90f81d322624ffc7478eeb23ba59e40ac8153280258d4b5d82c9297e394c8548fd5255a26847358031208e3f3c76d94dea48b52c483c8311132d4aae955898eaca7594c4cb5431930e263c2ee9430a157406c22b845120f252c48558997054226040339707248a2632a70c98b06b25004a708ec324d242a49b954798a32596aa64c99700ce084c8ee94012c6a5aec16490a91faa39b489e50ab932e263c85594c9130e263c2f5947912fe4442a3cc9972532265412e963ca9935aa497a8986a1570a844c7898100ce42ac4c385eb299251e2955c519234153264c785e712d6412cb8394c8a1570bd4b5454b1931e115c4c09079132e019c228901b296242aca9a9145133e5db414992ab2c62195c2f6946920964bcc24b97072802084ca639635132a4b2495f979d2412246c857832f243e074c0ea910527523f7484b5631a96242ac80d845708a241e4922576f95ea4adc57b5245932e54d4bb68213228a267c149898100ce4aea955c98f2a6a45144cf976d132e0a4c4c080672556195c8259707280252fc109815302b244bcb1a973705564b2473590d7257e00c448e891b12324914823576daeda263a955c981132e019c4c3898b131e54d48a2899f25ea3fec9555479933e262c1ac898f12ee412ca0096af9d8a5aba8a2d145131d4aae4cb82130526267c95dc98b06b25004b229736a15742ac4c34ffb86b2413c7fd9420a15752c44c78457130241e44cb806708a2406c855897710da179c84d904b224a) (ReplayFast.packedGroup 6 0x25cc4bc8965133e382c70c9093259e4df497f8f03130d5cee4ce82f52de956aead589829e0703ac0738b292b3a41e44c1899d2cba265c8a782631b52263c80d88791e065e244c0841725d13c0e4cb88791a0626545a28d35195a263c83c8b1113062edc2a185dd2686573c7818be92efe51bcb9d8f69126e3c5caf19379186e262caeb85672cda169ca908c792d893da62a189952b9e4d0c5db88791a062d1483c8b1113062fa4bbf946f2e165cec49b8f692bc630dca42898b08d6575c2b38565295e59b42d3952120a631e49bc96c4ae774d747a2507988ae260483c899700ce114480d973b28560a84a9791caa8575ceca158457130241e44cb806708a2116c223901b2f825b4c4ce896f1156063c4c6898710da539c49e8fc912061dc491d90991f2a5baabe0d7c12e7650ac22b898120f2265c033845120365b4c4c3818f131a26744558981132e019c14990f129f648544ca91d721ee24f4a879704af8350ac4ce88ab2e76115c4c09079132e019c228901b12e6257c4b8899f2f8226344c3912f132a212c9b283f12bf2571c91e898aa25f0a4c89782ab055a58d44c080672802084c0e392771cd6032c9fb803d0066077486b8155241d5cee80d845120f2115cb9d89971302019c14991caae775ceca15907908ae26044cb829300ce4ac41cd91d7242a2652958c99d2562261ab9dc98f285625cc4ce542b88ae260483c899700ce114480d96d328565cec8558eab2ad2115c4c09079132e019c228845b088e406c0ca89e7131a261c4369795133e23f4ac590230c1222d4ace91432c5a44a4a005795a8563aac4c3886d2156279c4c6973b2ad2116c0d0898b0bda17842a195f92f2a51bc45a92c7201e5a5caf490c7210e0bd4980542b88ae260483c899700ce114480d96d32856267cb9d90ab1d5655a422b898120f2265c033845108b6111c80d819513ce26344c388fd200250049b292c921ce57b4a2896dd21665502b6ed451289622d48c454518c1217d4ab6958aa59341e44cb82131d5642ac4f3898d2856267c0ca88fd08ae2604033845120364004a0081b12e7655a4b2e9639298e58d44ca92c92ef25bbc8a194510c1243dcac55001a0f20a4c4cb542b88ae260483c899700ce114480d96d31d56261c8558195033226340d0898b0bda5cecab48457130241e44cb806708a2116c223901b052650048598fc921ea50acb0d95f92de222d44909622ab27132cac99000ae775cec8558eab2ad2115c4c09079132e019c228845b088e406cbe08293131a261ca008961133e06844c585ed2dba3f24a15945520b643f2a2ad01b08a241e44cb84571302019c51889872f82263422d84470c1622d4493891928aa536ab9dc9871d56115c4c09079132e019c228901b2e760a84a9791caa8a3265c1a0921f25465582b9dceab215655a422b898120f2265c033845108b6111c80d97c1052650044c68be92e761fc44b1899f0342262c2f696dd250a5144afc573b932e2604033973b195e5f0463b96d3186e4e0c4c691af20264e2cbed8c4727263fbc0d882932802084c70c90931bd655a469b8b451b525974a63963505922c3c68192c904aa4c54595965521525274804912b1cd641d483993852dae41ec5e09003178a2f7c9c497dd18864e749c88ff52fae524c960899f2a12257c47e8ed51c16450c96f95ad1d9217b45db9186a58326040338293280258d496496d303625f044c6973b03424b044c589192bf13b5659589970526531c68189952cba2c3cb1a9639186e26348d782132d6231dc849898100ce257c47e8e0b228651942fa85ed258e262c628951b1fe25f8c1f896ef27b63b54ab0971128b64fdc4d98bb6ae7706ccb694eab9d565cec855898f249217ac8254eabae7625dc4c7573bae7642ac4c79249209617744c3573ba0f2265c4c78979052625944cf90ab08ae2604033845120365cec4c38213131e4bd42ee8543261e4a5c2cb8fab2e0e44bca63898d076226541a4884321ee536ab9dd079132e084c149899f2156115c4c0806708a2406cb9d82f52e0e5004b1a912f1d565cdc89896bd131a39cc12a83ad05563f5472a8e6d061e3a1c0ac92ad297e3c4c98090df236144ee0e8913aa27f44fc4c650aba156115c4c09079132e019c228901b2da539564c080671caa395c0698e4d01963f1c0e88f652e5d42ae855957b12de22ac22b898120f2265c03384512036467ca97898710da24f449a959d0a861784b35519fa15655ec4b78457130241e44cb806708a2406c4c7919f0542064c4c3898d0bce4aac8a29125133e084c95d519fa15655ec4c3919f131d55ee85588ab08ae260483c845108b6111c80d957b2a5e063c4c689871d064d94afc898b2962509ca9a925d132a265c033829323ae531c87b89712b9552c64c3818f131a22acafc898b036e25cc97a97010bba1a5ca58865d1d7d3a0e4c3818f132e055ca138973131a22acb3d92df2a2243dca738e831f924dbc4cf925306b25af4b2b9552aaf742ac83c8997131e55ec4c385430bba4ac497b976d05425e0a958d2b1131d55ee22b907908a2406cabd839b130e265c15082f5131e084c9bb976d226155ee855898f130e177477350aba156261a761cec31f8d42ae8558457130241e44cb806708a2406cabd82a1032a472aabdd57b10da3a5ca3c90ab08ae260483c899700ce)) (q (ReplayFast.packedGroup 6 0x232c2f88fc8ab172584ac55559932e105caac535390924d4a967d2cf13013ebe7d793eeaa5f527c82f4ed99db2267297fc96925fd49fe63b97d32faa311c8b393911fea4e0c8af8fef131a46bc5ee9389188645949cc966f19fa4174a4d95fb17522efca8d918519f2345c9db8d031fe634445a28d2f0966550aa78d4f1073d424e45487b7220149f693e90929ffb3ff484954dd906a537288dc8fd0cba441ab56d0c7128e4412a15d5cd28555deebbd96ad22354deeaca8994afbf2f74bef56d79752400aba7c2512e9d5f764828936a6d333ec9cc93ad1a2a59bc8c293b719ee4da2847d163211d594e4cb83112ca55f6eb5a904aa6e3260c9b8899ca717151420b905ea0db2ea48369074a1170a84188839eae2f426c34b956903853fb67f69716a11b034ca0054a3a946052ab03d6070d5e43cabecc995105e5f6293ed27d133d457612e82f328c54076951884728c55e86bd0899cae375c6c825508fa11e40746d6938f2742457484657e183ce4ffaa47d0f7231d3ffe7ff948ea16b56743d890b5132d4e1ebe587feab4f47ecad39706ac8359044c05497a21e4a8c4729420a17342e4a4b5083a1064e1aa4bd497270d4076841901ca11b4234bf057dfafbe422a809d01327155f56bef938aa007400c5e2507ba0062f0abe9d7d3178541ce839907aa11f423cbea508ba1165f6a9c5d38b2fb5422684497dca7134e24bee5077a0ee5b5ab43d68713194bc63da92f0a9cb035ca7254e981ae53a29fed3fd132d51c6a38941aa71b28ac9c65781af02262a8b6c58722d93ac6758899eae9b4c944c454eda9da2612799cf33131d413e827899ca6934d244c456279eba589ab5cc1a12d715946b2889889f233e44ba65603ac06263a866cf9321995d06ba0898eaabb087c39a51c190d24702b2cd65913395ebe88797aeaa53024ca945057a21e415aa57cc3f177e52bab0bcd9b2dfa3672b04cd152c123412bebd2a305ea4d4a93ad5990b214ed69da92749feb3fd4beb57139a1a5c4ab85d70b1f99494e4c592532c2e3f2aa5ad4b50a4d58ae594962b2ab93bbea369152a5274a4c777937aa0a7261ca3794db20a53c0e78197d6abd702a4af54e459312150ca02558f8ee6563a9dbd3b71c8a49fc696542b9f863f32a22c7192889414e9ba92b4a95f2f648715485a02a56742739706a343263c28c91a09fa701947e954d788fa535ab62d46f0c8e501a9bcc9890a9e3c5e4559404ab1f1eb4ac74f69882613cabecd7d913295726ace95c89e074e447fa57e391f224e2749c9831d265f8abd4d0152f514ae64c785dd2095527e2c685971f56527aa62d4c523955d56bdc90d2a22714eca2591c31e7a444a833d2f112694e363b48f2d2232241449d50a3a62a4c5c851564180825902bf1c2512b553fc6ab0921ea0eb41d4b6b57d98e524f7c7d7942da85a28249f852ffa5fe26727f9c99518ee5f4c5e197df131a46bc5ee908b2fb6311c8b393911fea5f5ca4d90752dae2ea45df8bd921125f74621916527323fccbec96092706457c7f78d032926546c7f897e319f24e3468893a51a5e4ebc722931122a6419c839900916562ca426484c52a853c564c6899f1e2a5d52a5dd4bb08d93fde9c48ff6ada307c484a567facfe419aad4caf515ee02b4ad45675acea26028cec193233947368e6899ca5e35674b969706adc34cbca325781a49219748f6816313194bfe4619620accb263c0ca941ca54b260c01a80a7281553e63d894f89f174b2ca25558d864a0c9cac6557784a2096c92c4f159e2a55dab09d0fb068e265c87b9612aacf4464bb38fc8a4330c8418f958cab532bd457b95a92432559a723c98f12f2391a737ce6f1f8d391e83c89831c8e263c80d897312ca26744cf82631f164a94b3292ff132a531c10c828f2f0256acb7085ed0cae260ca14966101464bc2b70d079130626744ca82192dc2531c147965d132e263c80d898d24b2261c43c85430bba5b448d391faa5ff4bfc2a18986accb0a0cb3252ff931e41e44b9899d1f164bfc4c1965d132e4d0c131898710f24ae2ba5d74b0b9d4bfe97f8543130d4bfe83c89831c8e263c4b98965133e3e2c80d899d04c64d744c6965d132e261c43c85dd25d2469c94b901525d64a8c8fd828f25224962952c98f130625944cf8973133a098c4c595e306b259848f48995254a261a7c5d07913062674b2e899704c6406cbc48981141a4b3a7e8d3db1fa14b3e4c385dd2349391e4c78e4712e62672afdd6d720ea41dc5a295fb20115a76b4e89869c8f41e44c1898f1c8e4b3a9d1d3a32fa9391e1318193131a261c1cb897312f224acb9d9791277626544cb93430a864ae62ee916f29b54b3e4c7897920f2260c4b9899d259e57644ca82632cba265c80d92b9221e182c45a89252e76261c2ee916f1c8d4ae64c7897920f2260c4b2899f12e6267496795d9132a098c16582c5041a0874b2e899720364ae47c58986a8db41cc8334f8ba68621e42a185dd22de391e8d3905f29b64054b83898ca2df20dc9ae858ca5730ab483c8983133a098c80d82f5209e5e2495c942926ce470c4c5898107420eb471e8a0d22de512c4c692cb13b65c1ca3b8987202a391c43c8f8b28d94b3e4c78973133a25e44b292cf20f2260c4cf82192dc259744cb898720f2260c1318283131e17744c1977f1302010490552cf931e) (ReplayFast.packedGroup 6 0x4ae495990cf249a4adc89e92310272544496f9252ab370954b0b94911b5247246568be92faa311c8b393911fea260c4c3959b0a1e145c2838b4528da2f045ef8ff729c5566e2ed86672095538e9c1915f1fde524c5f48987132e34d443c972329c6566c96a8e4b1bc63784a8391c7278e14fca8f52d98a864ae4959861d25a546564c0854f082e4652959d4912ef24acab26c989116e22d44c1907921e24c04a48977904aa09748e490c7256626544c385dd0a864a5cae792d32cfa188c432898b28de59341ac93c125b24bec4cf97c924f55f6e4c489872fb659744cb887922365edc4c385dd0a865a9288dc26321e15f6e4c38989130641e481d8989130641e491f97d7130e22dc45a85dd0a8657fcba692d321e24c044c585f729225de486397db06b24acc0ab899f2376446c8d68f7721f63f24b918996a47f261c2ee8543243657fc45a90f12ef2097494b8995106e48faa71d4d32b36538aaffc5f52bfd4726a48977928115f5ebeb8986ac7b3a2ca14558f88ca563a8e0c6070c361652acdc98329ae0f7c95953f9a7f2260abebc9890a8621b42f397d720be2624acd899d1156138ca0257d792ee2624acd899d115621b4beb85e7238258f477491caafaf2624acd899d1156406ca02535ba02a417ab1ed01520bd57aeaf5898aac9f593c4cb559bab362624b1e89832e524d6cbeb85432392470443685e712ee470c881929726a640744ca97c10082260496791cb2b8614543da845d1ed14b3e43685e7202a417ab1ec9890a86566c83c9404a6b74724acd935b13065ca48e1959b13124724beb935b1306150c8819353132a58f402092cf132d4d6e4c4854320f25012bebd1c92b365f5c4c1935b2e5226244bb933d1302153cb67936728095b3e4c089890a9e470443685e72396405482f57d79312150c4c4959b20f250128e4d1c904c6260a8e4c9890a862624acd90792809566e4c488ab221e566c2a191c913064d64beb935d2d1e26528e4c9890bce566c2a190c521e1566e4c4959b0a86532e12e977926a62652acdc98904c6150c4c4898320f2566c17a88ab116a443ca1090c725a65d342fa898b2a9e532aa75d4eb23925b3aa75c28301ae503aacdc9890a862634acd886d0bce25dca7589832f5e262445588b5221e4e048d08994a70351bc9c0931d255553ae4c6959b1312179ca7591a1132953ae4c494eb05ea43c2acdd59b04c6260aacdc5e710da417c80a91c112ee09741248255132a4964a75959b0a1e480cbbd559ba3f6503cace959b05260a0caac94c313014aae95595cf22de5c2a955c2f52de947068e0886d0bce25dc4c492ab133a22ac2a194ef131a2624a02946f202e41e42d39357130553be4ed8193280a417c49a901b2f514aae8e092ab04c6260a955d1c113124aac94c825d13294aae955898920f2486a955c9890a864aac4c488ab116a443c83c886d0bce25dca37901729de262ca0692d30c7648ec4cf91b505ea4b6a91dc98b25ea5c0aa06c64725a553be4c490792e994aae4c488b7116a4704a48907910da179c4bb898d13b6063c84d904b25563ca412e85172492265412a94ef20be51bc96990151df63d1c79f92cb281a48ec07494f5236a0bd4b819301218e0d7492a927b2dfa0b2410f92d91f2a229292ac995131a48247e194771f9a050c0a3882f24aa3f2c4528997061e087c38d921f13463c3c1ef9562a47740548e089771312179c0c7825d132a412c0c989db116a21b4bd4923b12720a4c7e1899729ea3f344a59254a81b26242f394ef131a41e49698977031e412c8e0825d132a098ca48898b0c3a0fc495954ef8a862622a7ac99f05ea5c0a8e0c98923822674455897729ea260cb9494ef130626742a193552206470aa77c98913065ca49ad91c31302012ca778995132e4734b1a54f5931247044ce88ab10da25dca7a940d132a4cf410c82c4a38347044c18989261621b42f38f6728a6440c783972923853c1e4c48543116a4684a6d916f13293d9e4c4930b0a86179c436905f2382260c4bb898d031e064c7b39729290a24d27b3c9890a8621b4a3792b91e8e417c7b38f071e523bec4c188b51dce4a8c94b85951de24f044d188a50e2e1c74b2e89969dcf2624455910f28fd4c767e088a4a3834c2c4c49299132a41e42a194052343443c45582f328fd4c2e985899505f626248d089832baa43c4b9451a1a3424c2c4ca82fb1312470488788ab26394686985899512ee26340c791a11dce4cf410c82c4a9df153ca774ee7a616265417d898d031e179c0c98ee7221e51fa985c98905ea43c498591a4a383262483c886d0bce25dc8e08195127a562ca24899f0bda18f44c586972e02413a985c98920f2486a8e0d7db23d20df41cb8ee6a477063c8999706a81b262483c91a10a3206540c7940d127a48ec4c651a59312260c9ad89810a9e179c8d2899723825972beccf3f280d47062f3898913064d6c4c0854f234a265c4369611238225dc9c082f521e25ca4aea94292fb2262c86f898d0326419abecd05f202a2624b0880a9014256d4b83898d202e536c41797d9114a4c2c8da96b2a7f34fe450791f8a1e3443c4559462a85b50b44ca4f95905e3f32840d6b521014266965898ca6af4d5c84c51139306267488990d326c6470a889d113130548ee31e9448ada7260c02591c2af8356741ca8934a7df))) (q (q (ReplayFast.packedGroup 6 0x40fc75f96c1214540fe30490cd131a22dc45a88fd29fa4cacae98fb51f92439ca1c4f158c1222dc4bc93012a9e431c78a5791a80617744c485432b2a4924bc896b50cae197481f92a305e60bd44c5899f132a4a5caf1926f2206096c4c08e692146405403396e720bd4c964c494f70a2a500c4bc85dd0a8622ac45b88b5221e565496993250bf2262c8ae8995207e4ae48219301292e41fc17a82ef24de49d494b85951302440cacc90492d2e502c0d9961b0b4e42d4b78971f2c3245d281fc98b0bba150c45a92492f225ad481f92a305ea0bbcacc8594a127182430588b5212652342c852759316024405c898123620f9c93a5043a18e17dc2f690432df156564c4959525ea261aacad595131241e490d8986ab2b2624a01910f11565bd2bc8d6b52601391e4c3865d0c763afca37548fa91e265ab26c1cf1329500e4c1898920f2261ca01926b1339500e4c48983130e41e4a01921aa42b4094833540393062624a7b898725ea146483c91c921e1597e4c1877f2cbd5c0e455899d05ea5c0aa7bc98929ee26744b99403242a22acb268e472f2226544c397292a6a2674aca884b2922470c881813d252d500e723964d052e261ca01899727c64bac43c92e913114f8e9f19280a807391c4c497d72c9a5aa4a019634a50359340c9898d032a53dc72389872f2226544ce8973131222acaca92812c725b9a9f1c9890a86261aa01d2a32b354856a7b8989133a59347239791132a25cc90a4e47930e26244c1907929ee2674455921aa9ef53dcb26892d125624a414b8e47130e500cbc882632cba26541628997043e4bac94f93e30d3245bc17a9290a2df26242a1916ea80759344c38989130641e4a7b89292435391ea7b964d12525f5c4c48195130e391c90d54f7a9ee261c4c4964d052e59744cb940325d621e4974516f8bba573c8b785cf1e763f147e65403ac9a53dcb2e8997280606540c98987131a21e4b4e9281930e17748f192b8ad3b59340c9898d130e0e5ca7b965d132e5e444ca82632806262445a88ab2e7617748b7969ca9ef500c4c4898320f250144c4964d2806260c83c94f72a6a4a048d982971262561c91f92030a1e53c419b8ea0a47f2624455964d2806260c83c94f72a6a4a0414b898725ea46cc91f94f12392518a91fc98911565934188923ea50306540c9898d280a4a04498946ea9ef260c4c4940320f25014b2697d7130626244c392f52d52265c83c829729ee4654a638994a9ef5f5cb268989115653dca01898320f246cc76c8995130e4bd4a3f9491298624cc45a90812d52265c43c82970bba4724bbc977b0a0e496c9ad898d28de3a848799607043e20dcadb54f7a102261c4c494032c9a260c83c91b3052e1774a7b94f12ebe426aa7bc989130641e4b2697d7130e4bd4b548997052e531c4ca85dd28064974840887923664d6c85f91cb29ee48fe4c494032c9a177485f898320f2265c14b94c7132a465443c92f5126648fc92d898ca103260cbeb8989130e4bd4a01964d20f246cc1c8839b03260d041a3898d280a4b4c99285f521e222d4455892313160aecb8190812a02267aa01c9890a86261a92dc29724b6500ca7294e91d3a026c34e8e7b2989500ea0189b9281d41de7ea9428ac9b59349518989130e150c83b899d206222ac4b99491240258d47b7899726a2427283bc9870bba2624b2692a305e60bd44ca92972ef24d72849c98d2bc641fc4cf90c72df64f048dd4eefa7664ec46289311254e3bbabedd5992361566ea48826320615e5ebcb82c6ac9b2624b26899d115625ccacd89871dd25764bed8994a13b42748498fc8afb7261c4ce8973131222ac2a1959526a258e4bed8f86ab3759344ce89891156260c83c921b130d5f6e84e8996ac9b59344c397db2cba265cacd929184c625cc4b2899f249e262c4c495f9131a21e4beb921b0a8617747238199031e4a440e19587234e53aaacdc98904c643c2bedc9872c9a38644c4898320f25f6c90d550d9a3e4b52bedc98912ca25cc70597d724fa5f6c878898d2a1a527458789832b364aa4804907718f224944c488b520f225944cf914f186e433c627910125a617bc9c1915f17d2260ca48825d132a530c6818da90bba4a9cbbc91c925d23f44a378ba92dae1a34283850f1df63e5c2ce8fc52faa32b45a2952125da347c6238fef28da2f74981916717824e249c88bd918863fd4871916519f630fc9cc8d15276659bc9db8d2d275a33dc8c29542a203150c4c450cf8a86433c959559b931225944cf898b06b24c02bedc989130641e44b2899f2e06262c2a19324a987260c1f685172811503ea0791fb0506530ab26d64d2cba265cbed959b130e21e4880898d1312150c2ee972929de577482f559b84c643c44c4564d9312260c83c964d2076261ab26c989130641e4bed898d2fae22d445b964d130e43c49808255218e566c96c8157031e070c9248199133e5c8c85b8996ae47262c4c19723250a4aca96cc9832b36262c4c490f1130e41e496c50b7842642dca8890fb2dfa544ca30559b931222ac887964d1db243c470588b7116a5f6c4c68e192e06267c7fe937d2b36055cb76559b930e26244c1907925b2566a867c62b25a5566e4c48983130e54544c6950d293a2c3c12a976f201241dc5d496d71a06265483c8c79186e5f5c6f58c512b3609544c185dd0a86) (ReplayFast.packedGroup 6 0x586cadc918f0b3220dc4ca4f639312150c80a819520be50647de8f63269243dc4398ebf132e463cad18067132a1fb43f489812c0e4f6ca16506fa806262ca7b89791312584cbe3954b2b2a41bca9a97850d2e412c28a81b702ae479c8e591fb130e586475d95492852502c749899504b655dc88195cf1f8e47dc4c6858d1cda431c1ac8fab108644f48dd94db1f7240b2837d403131653dc4bc96132f8e552c4c385dd25721a5c28a906f24ca472c9e7959d29f2587449d506fa9ee25e44c494032c26262c4c392b92dda26342ee86970a2a150cbe3954b2b2a5f5c0ca81b31ec64d24a25899729c243dc43288731d7e55b48c795a311fa26543ee93db20de4114af6506fa05a573c8378fd3023a1664105910327b24d74757940b04b656d484a908d27ad4f8613493e0ac27584c80a94131312500cbe3954b2b2a261c2a185dd291e561c432887910e6265c03389812b72527caea89952a763f42a47c989130e150c2ee9613202a5f1ca01954b28263ef4974887321ee5f5c43c8997231e265403389812b7254ec7e85613a8262624a0197c72a9656544c385430bba584cb8b91c3220604f42cb861b28955c5e1319402ac27261c2ee89892c265c5c95182f305ea26549ae9296ae2f584c4c385dd1312150ca098663133e195c4c694032f8e552caca94f712f25f5c8e194292e2e440c71e9707291e47eca7680d120ce0d041a38e5f2e69523eace89890a86277ca77948f2f7254ec4398fd11329419e87b839920cd523e4ef94ef1ec6523ab09c9870bba26242a194130cae2634a0197c72a9653dc4bc82512aee5c5cb8391fb233a584cace94ef2f724a8c17a8f08ae2f53dc4bc85152136063cb8b5613a80609a44ca94130cae2634abb8251130e17744c485430cc6267cbe3954b2b2a53dc4bc97d72e0e47ec8ce959d29de3d8cbdc96132a7621ccb5589971fa20c84ada91032b724b8c04f940aa8272624a0197c72a965654a7b89791316261c2a185dd282640548d195871cb643dc43288792832265c7a389c500c2019c4c095b9293e04f40a992032baa4a948e1940b212a142c28d899504b602947ec931927fa3c3ca088eff26da5b2a8d1d4132806261c2ee89892f8e552caca91a32386440cacc940313165654a7b8979130e2624be3954b28265ad44c691a32852029c05291c31cb2440c80a85dd0a864924beb92e9283243dc43c949f2d560d1c4cb96d32f12082cac6921900c226544c08f232c66267cac78f8b21ce48ac8ff92b501ca51da8d1d4f70bba2624a0190150a865f1caa58fff04d2265497494191f7a43dc43c899700ce2604a2595b91e7e527c9ed956d05ea16648d18fb728595ad6a09940329ee25e44c385dd1312150c4c597c72a965654beb96b50cba267cb9591c32852440c05280a72dd2566695182f5252d5ba61be96e9132e53e431e96e4add3486487d572b8cba196ca099015280653dc4bc89870bba26242a197c72a963ffc13489952e56417ca0c899721ee21cc75f90f300ce426c41b89810a365ba4adc960705ea468c9f85413930e17744c4941325460bcc17a9297132a56649ae5413a80653dc4bc89870bba26242a1898b2f8e552caca94131d8a2634820835f2d12470ca1491031cba04f4b0c92972e0e145484d81b702aa03dc8d380d724b2265ca948e8b069e43dc8125529aa524c7c4ca568984c6500a820d40329ee25e42ee898b13125f1caa595952b32470ca1491e92c325e34b8395fd1301566613194029d8b504ca0189870bba26242a1898b24925f1caa595952d6a3b148fb825b23b2470c1be9103027a0d4c2cb929728962104acc90409d8b1974b5a924929ee25e476290a30a2a426c0db968901ed504ea0194f712f2261c2ee898b2f8e552ca09898d2dda426c28a8ee92e0d586605480a12c3256d4b9f5413a80653dc4bc89870bba26242a192492f8e552caca97d72d6a19744cf972b132e43ec18b826323860df48f4978d1302504c28a909b1c8e59caa09c5431316428cad583532692512c8f1956d0bf220d4bcc51f793164f5c8fb944aae5753e443c972a9e47260422686191e46504aaa5c9892036552abe3d4032f8e0bcc4ca93252a6a26244c3854305ea4a8c2c683e713020244881959504c6470abe3c989280622ac88796f4a64b53dc4bc8989130e150c2ee93250d2e426c92481c3031e2634be3965b1c8e3afc969905f09c6424a992d32520362624a0189870bba5654bc892a305ea4a5c881915cadd326542ee8989252e0f9c4c090152dd1457613191c2af232624a0188ab221e5bd2992d3251312500ca7b8979130e17742a188ab116e22d488792d32f224ae4b47818f2dda2654932898b033217c44cf90e722ba0bd4ae795d70c4a55928aec26326b15e464c488ab221e5e448ae8994af23261c4c4854325a65e4488788ab2806186c2ee973b2b9d5e464c489870a864b4c99285dd115622d4887898b22ba2654bc892a305ea0bbcae792972b324d741b49532af23443c4c488ab2dea500a992d4f70a2a261c2ee8989115622d48879403131a4c9480d86092f224334b4789952126407c17a93011e2a431cbad5093a21e500c4c488ab29ee25e44c3898d20365e4495c968f132a56549b88609219a17742a188b513163c5495182f5252e1654849910327b25a5c7ff825b06d2502c7e380ab1fc6)) (q (ReplayFast.packedGroup 6 0x261aac0d58129c254d4a1356a1a80626240c796a0a93f063cb00536b841e097caf74f37a80a3cdca245113a6f6470a97cd2691f8e0e1c97c51dba3b6551c4c256a3831e261c4c685432e994cceab48199266541e62289078a2db2624b90940520f341e44c25123a92247ca9f0d3e1130552be83994af1ddd56c64c484512bfd5e6ebcd91429f233e44ad851f5a3ea448ab23d64724d62672b23d647221e40eab23d65305ea49acb7a56539306500c4c29653221e4efab29d653133a0bd4b23898328062614287916d2922518a8b6c9832efa265c9879408ac8f260ca01898508a22622b29d65311562622b29c98328064efc4c2551790e6545abf1d56d2fc63f32836d06d177d4b2e131834f20ed49c64c1940324e14de622e9378ac97592c88257d7a6ce5012b82c8ab13115d2e4cb88672e955d0eba18986a01717dc80555518f6a5542aa3cb2b2a8e2ca2b9ec8a90f7624d2bb3c7ab2ecd52dea5b84cca7eb074404b93f4ae2733ec6798d152e2542e66898d112ed633cabc0c98b01425e02bd0d7a11339585e8a79617133d50f64859142a6530a141cf54c1933a0944a604f1f931a3c7c994932328795226a019488ab13406c2289748a71f4f647e35071854641c2842c9851f921e94b41567fa93a41d483d8bdd27122ea45df8bd921c631148b2939f189e310498895e52cfd520e85f8986a97752eca414f199e323c84a235177a2ee2672a82c2132a094eae9d293ab21093c162228f04ab8b592cae24eed9dda2612bb8cf572ee13bb69918eeca7435b7c4cb508f8ede11fc8524f9d9f56417ca0c8fbd1f3a4cfa8b1d3a322c6423c9d08da9271e562485c50b1930e417c20d8213132d5b4e13182c4aa2f545c4c357a185ea5bd2a34d469130d3ac69f28996a8d351a4abe905ea33b262c9e792069e6b56743da87bd2772265aab8d571131943468688f35234d4d3e3dd934ea0ef41dc16555c5a6725712868c98710f2106ca35513f931a4c8c7e4890528c9592e2d4964aac1333f4b045207a40e262a978c28b132d53be4c4854d26695f0688797c0a9e721b4a7955918cba145434b5785906a23dca7d88bf1d7d4ae6a6c90e7059541162f6898b03424112a67c99d04a2533aa1ec5f728794b3617a92ccada307ccb68511da23a4882a7bcfb70ae54deea48826304be4deaa20d1030942470aacad10f28094ec6587898327664ec46289311255259feb3f9152a51b083c9465403a8062624aca899d1156261cb94944129ee25e495c97851312150c4ce88ab2b2254d4afc94052a764d44a25898d2ada17ccac394ef25e224d449f9209227e417ca37905309c63f0c86881431fca467479688fb1d6151064c49595133a22aca20940520f2512ca0189872e5253dc4bc92b92f0a5efc4ca97a102725b4c858973d24415e864c49595133a22aca7b89792f7e265495c9785130e5104a0195352e525e8442088352e0a265c108944b2fae4b2c15083112ca6591c4c09183239645b4ac352cbab2a26744c494f712f2500c95c95351156261cb9497bf132a5e8441a88412882501483c944b2f0a41bc4c692cb2d465ee449d91132412093c9b556a3aa6a5a8ca42916da2da527abebd595133a2624a7b897928064ae4a9a88ab130e5ca4bdf89952f4220d442094412f0a5f5c0db904b225a064c4c6969523c544b6a9a899d225a412c4c488ab2e52262cbd08841106a5c144cb82112546501483c944b20de2634a7792cb13b643dc432956d0692444c7ee8f3f1e7a3a247ff824f2e7a50648849015290a5c1c49d96192b6a4824b8d947528fa5ab4a3b8edf1c7e393c7638149294604bab82d44b2a6a2624a7c887924125c144c694ef2596414aa20c9890a86261a9b5c25926d5593694f964d28814ae695c89892b2a2674455940329ee25e4beb97bf2a9626544c385430bba3ba44cb82112f424a8c9a296ab06224852bd0c99d115645ecbd093629dd3262495c94f712f2261c2ee94030a8656544ce88ab10f24ba4a778ee925d54ae64c69403131256544ce88ab130e5ca4a7b89792f7e17744ca92b9132e08448fd9079271a0c449a2917b26c74d8c7ff91c2a71b2624aca94f712f2261c2ee89870a862674455934926a24e34a8751fb930e150c4ce88ab2809543e4c38543133a22aca7d950f2ada536a95cc989130e150c4ce88ab29f221e4b52506fadd65c14432893cac27406ca0257c7ab3a0a84ad15595a80653dc4bc89892b2a5f1caa5961320de4ae4a9a86972096055c8f3898723f64054ac388792af2527a8fdd4f70a36145428581b71312500caa591fb130e05740aa91e702ae54d4afc953b131a0344b8b94ed238650a48818e3d0b2e47844d085650ace3f64ab689a323ca3becb4552b9a0de2624a0197c72a965f5c95c9015130e150c2ee92e91f7a43dc43c8873132e54ec033918f13022654adc8fd0a57341bca7b89791312500cb0997c72a9656544c385430bba4ae434b85152d8649948e591fb2bf2263487095772386440c7b182f5255e5894ad34f63a52e165c951961b2f82518ab61d0df2d8541bea7b89791312500cb0997c72a9641bc80a8f632a6a412c0ab91e723ca527c4c388792af356e4abc4f63a0de500c4c594f712f22624b0997c72a965f5c4c385430bba4ae434b96ed0a16146c4c68f6324ca4f3ca7c899700ce5cb4b0f898121ee) (q (ReplayFast.packedGroup 6 0x43cc9128fcca8af431c1ac9456a26744cc4c756139316232cba356a1a71242245f591af17b1521ea8289969d0326342f6866d2285597e4c190792cbd445e2fb94489f47417c7d19138a75754d42ee9426ab4b56944c554af930e14e480b5385a026527483a900920e6400c5ee938918924e145e08bd921c631149ce93911fea41949c98fef22a64c44620939f273259bc67e905d2c1252bc9d5938522a64c449d79117254e3142afad4092bea47e2847d08f130545c68b88e8123d95646ac894871312479427396a0a90f24d40ca94872c26265c15096ad13065644a9a972cac275644a9a91a72d4326144c491e72a6a4794b509613131a51d4a7095c928e249aaa70c19529c15646a0196a1284e5994a3a93cf127949ae93581c2a0b33ffc1625471a79e24fa9f6d3ed23e53a26a0195fd13093c5e78b8988a0e3431c8385489832a4334a0d575187e24a5a7c9c1c324d7506c86dd0db130d51a6a4692d2a13317e484c50dba1b654d4a34899d131222ac93596ad20363e4a99fd4191f7a4cfaa34d46902ae436c0da81b72a6a5d4419a833d28064a8c2c689892912267c4c282f3132a4a8c2c690c51306440c2ca91a7132e3b7c744947104c62624a46940520b24b4aa44c98505e626541f38981218a260c88191a7132e3b7c74494892b2251c44c686631316098c8f7948d2386497c054945d249a025c9e695711d720b3aba8d75102ae436ca9a8989280626148b5826321e2518ca0296ad2afe522a8b5c989130649c4b569575930641e48e490f0a8d32624ba890db2a6a1a34a34898320f225cc4ce90c52392518aa34c68d0d0e500c4bc957d12e651a44c29327133a5bd420d8981254643144cb952d1dbf260c13182131d493e762c68f9d0b2d5d46a9a81b7036a436c0ab975102ba055476f910f22da55d2944d28922d555d6a018985133a260cabf9575203649aaabac983133a25cc887937b238555fe88194372afe54ba7c9c983280626144ce897326962604a1b937b23853b7e887977513125ab4a25901b13063b7ca0189852306469c4c0899727a63e4c2709575126e3d14131948caaeb2194aba4f93a0be3ef4abac8732ae93b7e88796ad13065dd480d944b1dbe3e4cb3e910304c6470ab3ec58d0b2e59f47ce899521f251f276fc34d069e443cb5689832eea406ca2589892aea3fa47de901521f226049f089952b9e3b7c2c692a310965894872898b223a0d9ca1495ab02ce5c3c4cb831126320a1410993feae1f3ef480a8f970836219cb879052adb74eecb6d8996a1cb443cb5697752036589480a89832896439430d898d2b4e520c20d84db132e51c4148826304264ee49b991e9069225b41d3899e9dbf5dd480d910f2d5a43e44c093e1132a260c131948ca23b44744c55575930655d4b7fc58d0b2e3eacb7f5575ab72440c4c091c327c20d9c4ca95cf203e55d2ba8c15721b606dcba8815721b63b7c81390db10da500c4c281572a6a469c858899726aa5244a65903113114d564368977058a3ffc19f90f11311409e4bb815721b606dc81397511dbe4d54a65899d2e0a47ca9aad0db02ae21b40db97511dbe25dca9a9355132a4f7ca4694ef2b054d564bb886d21b6055c0db97511dbe4d544c09403130a54d4023833f067653cc8d390292642265c45297c11ffe560c4539462a6ab500c4c29535264d3b7ea018985108e28444ce899529963b7aba8d403130a5d449aa9353133a2654a658edfaf5e3b7a813d403130a055c86d81b72922409cba8935526a640744ce8995221e3b7e8c191c5a38a2602813c7f52922500c4c28515291221b44bb815721b654d4b1d977d282a265c20982131302409c2c088a529de560a813d5cf0b2a26549518047204d4716a02916d20364f82bc7c25f2f1d5ab64c4907928095f5ebeb8988a1b7479c4c450cd83420664b8d547da7c22602ba6d0792e995c6e4c38989131651d4a01898f2e362634a3e96a321be260c88788b52d1e265486694272a6a055cae795d70ace2194a6d50cd933a22d44c6898b0bda55a486690db218e098c83f547da80651f4a0e50d9a8065072a3ec989131651d4a01898f2e362634a9a815728fa2194439901f21b22654b568983238a5982b56c98920f25d32a3ed403131e055ca9a8989131651d4b8d898d2d16169ca3e910f2c162654b47898320f25d32a3ed71b131a26244c585ed289551d6b8d8989131626342f688ab28955c6e4c48543130d56d683c8982a17333e485c51c5a18e4712b51d6a313113c7e2258f1ea6f34de44c45517aa2e261a899c5dd2265476e7ab91daac331ed449a4fffab3a0a4449a4e898a2a500c4c251e38a862622b1dc49d1306524480d963aa7d7500c4c287b527d55a564c795690cf13a4e4c1910307f141564c5898d02ca4152b51d0792d4542f685e89889e3f3d6478f5261a4c2260aa75d4eb1309569ead38984a2ef098c8bb5071a0e2267a9fad3f5130153cea798986abff57fc4c452b384c64aca927d24f1339472613191c8a9bb53744ce538ba716261aac9c4c72b254bfe97f899c9d333a647495365a6ca2622872d0e51311552e9b28988ac3755f4b0d5597ab2e2622a43d487131157eea4d95faa3b73d6c8ed572d930e26242a1940520be5cb4aa584e323955f664c4853f2fb2506275ecebd1f8d5d8ebb18994a25b5de49ae5597ab2e) (ReplayFast.packedGroup 6 0x340c657818f18ee30dc9c18be9131a261c8d79013188e4e4c7f788b505de443c95795f7176e5f4c5ee938918864e749c88ff5292626549ae8543278a267c9e48e0b032a38647fe937d11fa41fc8639675116e4d44b1c95350bc24eacb428deb02d605b47258c5122ca4e64b379635132e34d498d96df1b523fe44938e7b20f2164496995d30bee3fa48be966d2a1253fc20b841b293241845a2906c9ff3500c4c7818f131a2624455910f278a267c47e907f218e261c45a88b726a24becb5c8ff9059653642fb9188ac6b500c4c7963505264dcc4b187cb2d7158e64c389890a8626540c7898d2186536c2c989831f6e5b7c9f889972f9658d2b3ad403131222ac4ce8e0b116a22dc8879351195e52449e2907f21e25ebc4cf8ffd06be59d44b189271252258470c8deb26fa4abcb1c82f305de527c5db8997132a340c9e4898717d2263463b95f70a86392caaa962b284e4eac19e90c3058a260c73d80a1253958aebe997d520ca46bc5ee938918924e4c7f78c3718864e749c88ff5292626242a18d35132e36a4a48816b02da2bd46289165273259bc73d90790ede4b4cb1585f7293a54247e494d329322efc5d490752bf62d1458784a32a4939eea1491ef01d2260473d9558aaab261c2a1941b2aaa05ac9c590c3268159d6a489403131e59d49a889891156443c9e2899f293e263447e92fb058a0b2c83f90c721e222dc19e94272d0a552cb5c94d90bee4cac96956759312500c4c788ab133a524483f90c7221e4f144cf97af21e222d49a89675032a063c4c3898d11fa408c98d959d0fce1f6c4cb96b924f6509c9d5833d066a565c17991e7243e2654a6d8f0f26ba3ebab3ac989280622d49a89675130e3e5c8f196012aaa536c4c65675931222ac4ce9403131e5244bd790f1116a443c95782f3130e26548f1935d28365554869d5f10b2544664c790cd284d527ea4f898ea6a3500c4c793512232434c4c4898710e621e443285432afa265cb3a94052eea4b4c45b892f1262247c84c930f2cba5a3c4ca96ed2a6a055c80f95cf1d7e57c48168f3d2836481c91097e3031e431c7d8898d24f617dc87356ed931e2624b769427131a55a486685f729fa56ec4cf530fa806263c4c389890a86434c9a891192afa501448f8879132e21b4432887321ee260c98796ed284e463c4c69569219a2654aff94fd2dde5a041f893db1ff24fc2987c9832806263c4c389890a86434c88c92d310f2265c43288732a6a055c862930f2dfd597e179965f132944664ce89872ceb26244558e4521a74d44a01898f1312261c439887910ca150cabe899721a654d40ab9675131a44644ce88ab2bf2512cb7597852c765bfa88cd40326a259d44c3898f10e62194abe8879132e434c0ae815502ae54d44c4854320f2260c80d90f72b4644641ac96052b02553caf19497067a096c2c6963f2b5e56e48a5828713024c649365675a93e263a88cd403131e262483c898326a2261c43988652afa21e44cb90d302ae54d42a1901b2b46597475f91192ad249acac0910f11565a3c4ca912d2b8e4a8cb7a5119931a23f44c490791306406c99594fd2bda1f148739119116e118c232893b2b0259d2869d403131e262483c8983284e5074ab490cd032e4f3c4cf94fd265657b4869965d2b0222dc87350d39f3226748699036a6a3500c4c793512e36063c9355351a806263cb8d818f26a2055ca0e535193125c6ca01898f21c226749a8818f13164cc49b294ef280a5dd4492891f2d36260c86c899d2806263c8669569131254d486289872842586cab68eeb25295a6ea01898f2e36063c4c589892d1e50744ca89872a6a219480f5351a806263cb8d818f1316262480d9079130650744c3953502ae477c8f3887310ca265cad1d337203e56e4b5f5581a806263c0c7898d130e06544c495c92b0221944398879132e597487e8ebf11fa568c3d693512ad24334a7e969b2b754d46ae495812806263c4c38879132e21b4b2e8195031e26344c490fd1d7e568c3d193510f5a5f1c47e886521ee4eac79997bd2c3e3e64ab385f72452501c4c0901b27c24f4c03393db04265f2c3f5912d1fe1559eab390e72ccd587ea01898f130e5604a13815502ba4eacae48879132e59740ca818f131a262487e8ebf2b461e8c9a887ad2e5a5f1c47e887321ee5c6cb7b961f21e63f742fa9467280e406ca00959301b6035412d94291d164254a31820b2fc253fab33c8cf24f6471c7d88fa72cce164c8968994a6a3500c4c7818f131a43f44c38873032a4d448378f2d2f095ef6a01898f031e5c6c1ac89872b02509c0aa815d1e664eac0ca898d2b9243f475f95a32e5a21e44cb97c72cba21cc43290f72cc22654bde8ec31d323b04a0093172c8a58f47e34ec3a806263c0c7898d1312406c0489407130217d482283e727b640babded403131e06540c7898d2b461eb43d190fd2e36261c033961f130220dc91483e72ace474487385932f7a1acc81694390156452a760ce9906b205540ae94012c8a3b041de83310666476476193fe9d83500474c8359262a3b04b1ec25b2c7a4f12ac0d5c92806263c0c7971b131a0654ac055c9a3ce2622a70c9632cb94ca61c28311265151d64cf87c72bd95cb61318f349d134eaca4889892076150c80d90792c76470c4c1858d2f1a04f44c08e89284d48964c3898d2e86))))) (q (q (q (ReplayFast.packedGroup 6 0x500c8fc8f711e363d84a0a55b3a73e098c9b35683a8064e7c4c696832646478e3049142ab03524488790c711be4d7a9b4d0ff132d4f469e88994a3eb098c8fa5159a73e3d747af9158a66b4cd44c453b1a8062d0a9cfd40313094e4ebe997d517ba4e246248c45273a4e447fa906527263fbc9818c3f273e4ec49b451c7a38e53f28fed2a3218a47f2ac8c5dd2f19572688196fea6bb065c935549fa03641e4a14528d85224a32aded5bd0c4647e2799d74d13114b469688988a6a354d48f381572b9d491e4b09246ad3f500c4c289872d3e469aa01d403131e4d447998987293e260c9ae95c92b222674131958123c656cc9b895352db6417aae4d35d2806263ca4f89831e664d44ae49665126e5674b94899d04c60b14866935f130e478cb7a833d284e50740c7971b280a05ac80d9428a19b4334b32d35d2806263ca4f8983130e4d444c49665291247944cf96db12be4872866d403293e260c9ae8f3326a2572449b959d219a267c4b095d91a062654b94899d29c2265c3de87a70f6e37ac69a8e0b1c323ff49be82630596261c8f18da916222fa465789892686501480d92c7202a105c37a94852f524c544c08d1f131a31dcb8d9077203230dcbc591af21fa0d4cafd9383176e404c62893c92bee5b5c5d48c4722be392c5ee8bbf22ce3fbc9c4939118863fd48b2949325aa3674a84894526554b1ea0193511e66527c4c18b1126ba36a4ae48937131e5ca44ce898704c6478c866899f1c1638647fe937d29c2265c4b08deb0f6e5674aec87bd168a26544c49343280a406c5f48caf23ca417cb0a9427283a3cbc2ef85d9258e063c99594fd186e579c4c6971b2a123e6487e95e52f56541c62891e91c960bd45db8ff2a19b4d74a01898f293e260cace9729133a098c16290cd223249ac0c7971b067a493ab94d59d26ba500c4c7949f1306261c79993511312257c4cf95d90a8643344ca97291096391427292ef2e3648f4744958724ce44b4881941f2e92431c85152ef9312063ca4292eeab93500c4c78a39133e43344c38f3326a2572493593ab031e5a944c6535da806263ca4f8983130e3ccc9a8898926ba2674acb8a2d12c6267c8669119291249ac9d595c902ae479449b818f2d16561c904898d2e364b1ca5793cb2d8a43f41ac901b09c642bcb30954521463a6418b89951d3e4f5cad28fc727b645c49ec8fe5205d56cea4f94032b3d565ea01949f1306263c9ae899d1e665604a0e953528362624acb9209279e56ccacf898b23965f040ab908b2d1e265c4ca93432bad5f069ae899d2396500ca4f8f33130656044c7941b279e5c6ca0e93512f825c1a8e5d1e713115c1ea9a8983130e561c82f95952e52138cb835597a806527c4c1935d133a3cccac0941d130e4d44a7c893f132e56743da95972e52472aa4fc9871e6626242a196aca9d741e4bba5371a80650729aecf3326a2500c4c789712b213cce7999403131e4d74b8d818f131222ac8879351203641e44c1941d26e2479480a84e329d53cce799898926ba262ca4f9403131e5c6c0c788ab133a50748f3815725a6573c31192b3225a5ebc9334f33932a4b844c4549fa806263c9ae971b031e54d4a0e560597d24e229aed40326ba58149ae9403131e262445a93512836527ca0e8987131a479c799968b0b4e4b844ca93db2cb14b86455899d05e609748785659931222d4a0188ab133a267cb2c949f131a4d449ae941d2a6a479ca6d92e12cea443c89690c30b26260c7db968f29c24e82b2cd35d2806263c4c488ab133a22d49a89659293e5074a0d898d2a6a4f3c97d898723ce055ca63968b29b626542d38837225a434ab2cc99f26ba500c4c789891156267445a88b7293e5074a0d898d2ad24f3cb2c929520863efcb7d95f11f4e167c4c34fa7aa6a26247e68fa723ce055c2ca5659a806263c4c488ab133a4d74a0d93cf2ad25074a9a949f131a267c45a910f26a25964a4b899502ae479c4c394af2d16536c2d2859b0b4e4cbca3a95f10f924a0abe4c2552f913ccea01898f13123e642fa9188a6bb26244c38543280632bc4c7818f131222ac4ce935d292e4d44bd78263130609744ca8f3302da314461b8be9131a261c45b82552ede2c3c0b48b9f2ad241e4b0b8e0b032a3864951954f1ffa4df44cf88fd116a405c44f8deb0b1620dc2ef85d925a62edc87990432c2a51946d48ef924fe57fc8485017a806263c0c7898d26a220dca6d4f33931e063c4c689871312509c9d58f3323ce5a2c80b92c72a054d76a018987131222ac4ce935d04c609744c189952d464eac79991e721855a8e88789891156500c4c7899d116e22d49ae96a32842098c4c19079130e55a4866899f2c7205a40b5816d12c6150c96989892806263c0c7898d0bee17d430388ab133a098c4c1907904ba26544c388b5116e4d44bbc96ef25664724adb8f271ef63bdc244848f295652cc29294f70b32177c28f9607227d53de7a194f6ad472624131898320f209544c3836905de0bd42a197792d464b4c959859121324adcbed5639a6ba2624455899d04c6500c4c793cf032a4d4449c963925f643344cf898320f209540c7898d130e22dc8879421218e5ae4b7e8f7f0592087c2a197792b6e4b4c7b997a4ac73500c4c789891156267488787f30fbe597cb5c90c728414d764c488ab133a500c4c790f105e6) (ReplayFast.packedGroup 6 0x26244c385dd116a59842a1959721e25ebca3782f51f864b727a2cf451ec2260aba8c6230b314ba67b089829e8b5e2488789891e8a22acb9d4f459e8a2624bc4910f1156267412f82f328fd3d164c385dd1312150c7a29611130254b497497ab132e5d444ca4f45930e262497497ab132e1774bc4910f2c2226049518ea510965bd2752c995038e0104107825f23715d462ee97512b36084c7525789930e17744c4961113025e249df92e90a8640f44c190151d1244b4bd5946f2896406c4cb8f3f1e8a26540e3964100824fdc73e820f04be40ac89b92a31d9a3b5c2ca858d1f963d0c7788fe926723b9474990c107f65334a5485ae9e8b26249748987207a5eac4cb9485277e260c7a2899d24a22674425959b12e65efc9dd525192e624d27a2c98713125e2497485dd0a8640f4a429661126e3d14bda93bf1306098c9b85789af1226744b992512f125efc4c385dd13124944bc4899d2ca647d4b108f612c222604ac892a1292253ec8f9883f1fe6265c1098fff05925aa4a73973d24da267cb7b88c122823cda936c2a32a0a3f6c7e488cb24c2262ab54c99704260b24a4891f32546092cb1090c713020c44b54926d2d760d2486d815302b23a3c890920d20964bfc4cf82ad22fe4a2297fd2ff2f013fce4c385dd13125eac2a1905eab9b3f54a3b52a1930e5e244ce96530bba4944b108f61131258444c0959120b2265cbd592a122d251acae68ff31f9a4a7c46588c122ad3fce45f88c922af267c4c5915724bd4a7e4cb97ab1f8a4a7c7f991412c8d47d6b10899d130e21148fa91cd20b2265cbd587211f5a229282cc21320b15e264c397892ca5533682f9405290a5332bc4c9871312098c8519646a4a3261cb2989950bba2624b08898124a2097c7b09788a4a3261c80d96469f5b3eb492851139ec2444c4c14efd8bba507434b51c9a5464f428a5d5f7229556d613195b523913d367a68efca27702a49eb920d04b60a6c89d5661930e1774b30898713125c34b08854f12625012b30c9870bba59844c489812d4a24c44368f611306150c81e901b04c647f475856a5930e17744c496a5221e24a44558f611306150c8d3946f132e45c49c9901b04c647f4b7a53938bba1a5c92489892726150c969863b131a06449355171a83a098c9dd56a5930e40f4b528979130e17744c490791306150c13191a72776265ab52c9870bba26242a1940520be5214866893f27261a5cb529249131a06449355661931254d4b308f611306098c9dd89972a8b261c2a191a6acc350744bc96c4a297241449d57198ace15b44c5971922955b16a9a90db21353c664ca83e10d6a5b7aba2c8bf11825d129cfd3230ca950f64c6955128794e4e4c785dd21355ecebd989e727554ec69d89392aadf55bc9cf572dae5a4e7abebd7d7273d44ce899939ea70b4ec49c2508fa11e4e7aabfd57f273d4d3e9a7939ea6d74dac9cf55b1ab624e7aa8bd517273d4de69bc939ea6674ccc9cf5619ac324e7a9b3d367273d500ea018f189e0b3c149cf5721ae424e7a868d0d1273d3c7e78f939e9e6b3cd49cf573dae7a4e7a776d4031dd95626ac4939eacff4ec4b3f513fa27e4e7a842d4032109551eaa3939ea95f1ed49cf5767aece4e7a777d3b11ddd51b69d8946ca0e74ec48395075a76241d27d9cfb3273d3b7676e939ea02340449cf5169a2d24e7a8cbd197273d5df6a01977ca3e347c49cf4e519ca24e7abd3d4032f4d59c6b38939eabfb57f49cf5725a8065c929a6d40326995d16ba2939ea26b44d49cf50a5a14a4e7ab64d6c9273d3fae7f5939eaa4f500ca9355979dba4e7aa9fd53f273d3906720939eaabf500caaf5687ad0e4e7a8bcd179273d5846b08939eabdf57bc9cf51bda80646f29dfd3bf273d4ef69de939ea6974d2c9cf50a3a6ce4e7a991d323273d48e691c939ea46748cc9cf51cfa806473a8c1d183273d42fe85f939ea31b46349cf51aba3564e7a8dbd403236d46a68d4939ea34f469c9cf5161a80645828a4d403229145068a0939ea25b103c9cf4e8988164e7aa2ed40328b94bbe25a939e9ea73d4c9cf5447a806511a88cc513273d3fce3d4939eaf57106c9cf532b8f4a4e7a96ac7b3273d57de3d5939eabf71ef49cf578b8f6a4e7a80cc415273d41de209939ea62b14349cf57a98a064e7aa42c4e1273d4b1e231939ea9c314149cf5489942e4e7ab8dc511273d507628a939ea19b136c9cf5729942a4e7a737c44b273d5c3622e939eab0f135c9cf532789b24e7a8e2c4bd273d3b4e26a939eaaa312fc9cf5217a806485aa0bd403282d5056a0194149d6343dc43c8eb0a5af4e7c96b9550abeb260c1f895f4aee34e7ca018f5b2ee15adeab496b7284d598eb31939ea3b3500c8de5693ad264e7aa67c35903420bbc4b1897912e2533ca1091d9221e0d347698ecf1da22624a13939f238a5cb41ac81a12a6a479c8d389871d7e24dc993958724122604a2d91d3215e5c3419991ed279a39ba8e2d01b04c60d64177837d221e2624a028543130d5c364cf82ef1316474c050970d06a649a2b32d57d2cca26549cf89892a7e150c8e25665a73e5cb449b8a111312150c7a256dbae5a4e7a9b8d39f20764efca454f619ec2262297acf6113114e1e9cf87b5270d3d864c3939f1ec222ac4ce90790a1e472497a4f61930e41e481d52f59156267497a90f09e37)) (q (ReplayFast.packedGroup 6 0x3c12bdcd641131d3adea9a8eb71f563adcbc597b92c3221cca35899d2a6a45a44cb8157277e260cb5f8ebf2ece3f829f4c8cf27d15afe4c4953f203e5afa7f0d46b133a3adc9df898322d25864bc590f72f7221cc4c491e702aa055c0ae95352076568e13189970426406c8a0970d293e568c7f0898113160284ad08e489d6f2624a35899d2a6a45a44cb82132a5e436c0ab91e7277e260cb9682632da624ec49a97b91dbe0b1c1458eb72b3e21cc88181b1266e262c75f93d72ece23f48f7949f131a2604a2490ed20ee46f4a0195eb2fb25064a23923320aa3c0479294b6aa33535ca8c91a8aaaf555c75f546baa6a54bca358ea510ca21cc4c48e45277e57f48f390e92036260c4c0943728963cf47e691c31f6a45da752d169132e4a8c42595fd13023a949df8982a8d754d449a893d28d6210441a942b290a3912a35d169132e5864109893522464efc4c15123ab3a5cb489182c4a85750aca354eedaf563bb2a97d641131d472642591c8a4e3098c93895b4a373098ca1451c79bc637844a1888b238d5c26b848f3d0afa15dc2c08583237254bc86692d2a3735c2479e8577289646e44ce92a32f5e098caba89889f57263ca0e909aae1346e44ce964d2dfe262cb84978b1f5615dc2c092a32ada5eb47cf949706b25dd44cf57adaf16262c4ce9619126e5eb44b19209131e267c96b835923d242bca4883171316258c4cf83591312512cb6494cf22395c26b7f898b2c9a46e44ce8fab0afa15dc2c192a31b522624b848f3d2ada44d4a3f910f29d6591c4c18981249e267cafd89971d4a210cb7b8965223e263aafdd5fb1e6645a289acfab2c9a55b461b938313125bfc628898b1c3246e4705899d0b062edc2be8577254609741318255049256d44ca8d0313062c3c89a8e4124e2212442193db277e41d46578deb2a4222dc83d954f2ede585c5ee97df133e3ff48048c472a0e4df483991671c962efc9cd8bd91fde42246219165272e3fd4a498be9234e51bca6d8d371f8a31e4a86570993122674969944b20f2443cb848982adff5bfcb20898eadff5bfc4c18fab2c9a156cab691b9133a15f42c182632f5e5994b6d8934a23f098cbd79664adff46e42bb92a32dfe2624a7596f4aeeb258cbf156ff8aee46e42c092a32dfe5dd49698623214a5244a3156ffa0f22622799ca39126d5b9648095f7126d59368dc964d10863e7c9df899d132a262481e901b2e1a4f844c0564da54615dc8dc964d2dca2674bdd964128420d644c591931e662632b72d1b9133a59342c1857d0aee160495189832dea59044c7834d13125b94b7f8fe9223e262c0d083592239447eb2089892dca263c88f86250c4626348aa81911f255eee88793beac9b267c7d591b9133a160c2be85770b0259044c7964d2f76443cbba96e5277e262480d948521325bfc7dd946f29b64dd49628fc31306443c1ca838f127e50cc4b192ca9f773cf4ab657bbac9a59044c78fab133e160c2be85770b025eec0c8898d21e6536c7dd886528cd3eee4c68fbb143e3f34b7f95ff264e51caa33c98d1f9a5bfcaff932728cd5eee8dc899d2546518c13192a323722674b20898f28c65244bdd964d2f56265c4cf85770b02260c85289892d5a5b2483c92d32182188c935898b042622dc49497c92d7159362be85770b02160c7ce51b9909626544208fab0afa15dc2c08583254608644c489952bfa3c5c455898120f2512c4c18f3d2dfe097c75280412ada265c8dc95fb2f5659347e285ceaf2f24dc51a8938afbb5f7451a9010af1357dcaa89446afbb57dcbee574dae9a2622ba5c997203e150cbd5974aabc30f9caf05653a352173aa84d14f2a12267a930c03f24c1591eb238988ac8326244c396412ca65e2488788ab2e75591e2a7970d28095e264c49789130e5904b29964726f6428abc4d789130e21e44cb886d2c82594c87b897912e625944ce899f0426098c17a979723d15906b208f6113055906b209789130e21e44cb821310ca21cc4c4854321ee1774acd907713025aecae48f612d8a43349698f172dfe26748818edead8b3d84bc4898710ca21cc2a185dd2d8a542c951952d25ba50d2ae4c9872f1221e44cb886510e626242a196410bba25cc492899d277e512cae48edeab372624acd959d2e4a261c2ee85431f3a440cbc48879132e590476f899d115652bc4b9937aab37261c2ee89890a863e74b20978910f2265c10995d9058a2654508959aa3bb405483b97ab1302265c10991dca42f50643229216a95f261c81e901b238559064c3964112fa3d844c18989283a52bc4c095911e8a40f480d91129e8b22acb2054af9312261ca5791d8ac8359047b08982ac8359044c3899d1312150cbc485dd1e8a486cbba92d321324ba4b4789952b9e3cf44bc88b727d62194b0d891f2ada3c84b05902d1f623ed475f920727a94ba64c3941d0bba25e484d4f45930e50742ee8f4512f2426a7a2c9872f123d1443c89969e8b267486d89892e1a260480d89870a865074bc490f70bba21b4ada91fd27c959064c388732f135e244c4964111562672b20d6411316261c7a29789221e17744c4961113024ba413197af27ee3d8477e88b52cc247bc92485432b2e02a4a3791a72a5a43c483f92090c7e482c4cb82ef02ce3a5413f93732b8a57329fbc97d12da4f0c4cf56419e8a4ba413189792f12) (q (ReplayFast.packedGroup 6 0xd64748816122093a4690488fb133e474c4c694d5221e3a440d48359064239dc0bd8e7f2a7e51dc4c08e752076262483c898320363f8ca4f8e992816096c01c802f253539de4c688fb133e4824a6a81a923a63a441908e7725ca4674b468e7f28ee3f547518e9f1d4e3aa4721910f1c89390e72189891ea6265c7f190792e1a260c4c0948b0072268402f8e4d1d16516c7708e78a5cb263447d899f241206a49729477241223ec8e98fd51d523a7c8878989131a54fc4c08901207641e44c1976b29164f844ca85432a764f6ca9652e5a41223ec8e9910f2a7e240481d8981221e5ee4abe898d13123f8c80d907913064f5c12d976b25ca522c9f090a7220626549ed85430b195a2eb20968b131d3cfe83b94169ddb257cbdc5417aaa2511a7a9d641131e261cbd58f5b1ebe3d4c7f18f5710f2505c776901b1e7e2634aa8890522aa260cba49603073a262480c898100825514b0a9271132a54d49d592c5268648f4ab49211244a267c4af92b92bd9580e4c7898d120a3f8c9359603133e48444af893f11562622908c983133a48448dc4f3f832e06449354eeda82e59044c789872f565e247765417930e59044c794172aa23cfc4c65417930e21e4b20898f2f563d6c7af8f53282e511c80d97291306477c9e79797126e26748878263285205ac9af51278082449c7eb577f91565ee28efd64123be3d5c7af94272a6a261c8d397ab2efe3cfcaa28547131a4354bee97892976415abbfd5352efd59ee4c1964124c6509c4c489872a6a5e328aad55122a949869308982a42305ac9085019a0325c34a234eed931a06440cb926aaa2b2efc5e08bb72a2a51b28aad7ab1eb63d7c7a98f5722aa3bb279fd76b2d3d450e2a185dd1d6d4556b9494469edf3dc47b791549eab3d5c7aa898922825122a53c255294d51fea3f858d05ea055c4c49641284e55a4864898d264651948a18f3f1ca2262cb2090c9131a469c4cb967b13064cd4bdc957d29994cd613190f0acf75904a1381a1133e55a4b9496ad2cf64cd49239300a8ff150c4c450f7aafa24da8fcd77d23f240d44cb567b85ea4f3cb3d90f72f2e24dc887947f2b6a262276ec9631db93ade2cb9709252d5de65df8bdea4e35244ada92712ef259044ce88ab1d6e38648b6825720e2507cac291f721fa26348708191284947de2a18986ab0b43a48f39584a0e3507c86390dd133e262c0d0907123ce47da75bd5b5292249c44ce88ab21ba3adc704927d23e65d144c351f3ab6a5244938899d115643744cf914f283e431c8f9917b1b525de4b208caf131a31e4870898717d2150cabe916d0496095c8658e41186e4de4b90944b207a2edc4c08b11258e55fc973923d0322262ca6e92f92b524fbc89595f72dca4e1449b90bd17a22f3c9048fe52c9555fe4c385432a6a43a4aa2957f0c4a265c4c592412a0945b6ada899d1156261c9df8982ae8b56d44ce88ab0a865d148b68982ae8b56d4a489271133a22ac86e899f2ef25d142f6898b034245ec87993ab1d36521aba2d5b5133a22ac2a1944aa90f5514a4357a591825e94ba25071a1ba41c4a0f53478c8a511a809d53502ae583a879d5b5292249c4a0f90c70a86095c8fb5065931617b4bcd9572aef359044c75271930e56d44ce884b132a097c4c190790a863c5aadac25d04c656d4938899513065ca44c79779108620dc83289870a865c2496993512192509c4c6956921e617b42fa901313164f6c4849346a0cb261c87b8849106e210c951898f2e124d44864942720ca4f94ab4899710ce53f2bbcd271131e5de48529267284e541c4c385431d62586c17a8590a0cb263ca1390c9131a261cb94854325a617b49e7898aaa0f49c4ada898f2ef2499ca1390c9131a098c4c19729130e150c96985ed131655a49e7901329de541a809d6152b0e5192a83d2712b6a263c12e89952ef2429493394272192263413189832e52261c2a192d30bda262c0d0899f0bea541c6578c7717d246bc809906518a2457c7f78ffd292237ac12482551c82527483a8fb31b524c54bd48b0f1a06166c2d285a72c0e4bb4af395b72dbe4c0cb6b8ba9043e265c5ee93891892459c9c88ff5277e22ac45b8c371c16585cbb78c4320124594a369399178259bca8d8cf7230a3444b898e4b26fa3864b3489292d2e401aba8d1ab28c942964c3825504c6260ca489779214a49c44c7825d132a56d4b9485e12ea2150c96990992532262c2cc812522d246c4864898d284e55a491e8ef52f525eec95b90c710da417ca378f432352191cbb18f511e214ade8629420a363262c1b591b1256e22c49df5169aef2150c93895c7131d5d462a1975125a53ade4ce88ab12de47caa45d01b20f2470aa02c9890a8650149df948aaed754d42ee90c8a927260c89d826323dd5ee6bdc8986abeb0fc4afa505da0ba524cbb58cfaaf734efc4c197b91312150c75b9169132e4dac4c5914b25ae5e2cb0c9663284e4eac91a90f723b2084c9bd834113024dc4951952ca6d74efc4c197b91312150c75b953f21fa26044c694052192406c2ee937b26d6470cb7fd52d22065bfc2cb514baf723adc8a5898d2c8243228a5d3bf1306452c13197b922d2265cb96955720b1452e8a593bf130626248b48997133a39149a4914104264fb48919754a6d74decbeb5123a2464dacab55123af16448aafad5f5211e) (ReplayFast.packedGroup 6 0x37ac10994a728363864bb895f72f124bd49be97a9262a3cfc87b8e89195e443c45a97531f8e44ac94990732a2a400c5ef96a12fbe31246218be91d023e248644e81a70631dc740901118a2457c9768fef238e392c8b3916527224e647fa951b230a59bc85c93032e2544ee893914312c2267a808c59b0ce251928a1d1d313125d14bee899d131241e48e991432f724044bc490f10b8643128a1d32b1ea64eec4cb560183225802beec98920f2150c78b51cfa3a6473cabe97dca24f57dc776c9832656474c4c48f53132e3f8c79f898124e247bc9eb828b131249c47a9899704260b12995d1d32aa226247f1932b1dda3cfc4c0912722862652893d1271305450e4c4854323a655449958eed13063cfc4c08fe32286241489d859f0b4e4f6ca0e90f7221e22ac45a899d29824f647ad8edd133e4f140d083592e06096c9d5960b0b2640b4ad24f5b920a4cac87b88ab133a3d5c7ad85b70b7a51fc8b0541d931e1774a0e8979213544ee8a189890a8644ecbdc88ab133a3d5c7ad8f5f226649840cb9569227d49864c491d326563cfc4c095511dda3f8c93089890a86450c89d91d32f7222ac4ce8fe32aa24cac7768f3f1302260c88794c127b2505c95196f4a7b3260c88193d92426497aa0bc9892756150c2c6513b92f2258c4c7899f2afa0684b459426a28726248e9932b1e7e2604aa88eed13063d4c4cb8fe32286267489d974523dd450e4c491d326565544776914313053cfeb868f3ea287474c4c48f53132e49c48a189812e1a41dca0b932b2775450e4c491d32aa2450cb2091cf2a5e267c48592711ea6265c1488f571ebe4ae485185431fc63d6c8e4943d275659ec94b907924ba4212a1ec98924e23d4c4cb91c91eae54bc4cf8f5f22860a4495c91d31216150c8e795511fc6065cab4943d28ca17d499788af2d5a545ca0290dd1fae5e344ca85b70efa4162851d0a32bfe59447ce81972ad25b827cec157284d54be8a191cf2c8226247a989971fc60684a978f9d202a41dcbc78981007e49c491e967b239204ec09c97a327ea515cad24f9da286590491e8157228606844c4854327563f8c7ce91032b123c5abc7d143034226242a191d31ea6265c7f18f571eb63d7c83b8981052259ec93893ab20f2472492e9297210b265425090852f1d54be4c491d3115657e2a0dd7452775473e8e789891ea6265c93893baa39f450c8e9955113123f8c99587fd12ce3bb48e7899f13020684b3d5143ac82263a8e9d1d32c82263a7d5c8ab12e65ee28e9c98d23a606440cb926aa4c75ed402389949ddb41e4b8d945ca3a7474c4ce89891fc622acbdc8eed12e6267c9bc8981247a54d48f396ad13065e3493151d3931a474c7d59641219143162a190c4af4322ac887927127893eaeb20898ea267263c2ee89891ea6265c8998fab2f72260c88788ab2f423b7c8819142a3a726348e989892836443c455952f133e49c49e2552faa5e055c4c6952f032e474caba941b1f1226244558e0b186e4e0c45a910f2bee436c657953518f23d4c69b899723b6527483a8f5f1eae54245db85432b6a41ec87897af278a3ff4be2886d10ca24c46f595e725ba38640aa815d25c20bbc5d48c5126fa2fa44ca8d03215a4f245df915f2faa430c7258bd91fde311c4c18b1121c6459caf2926b2cfe30fc9c8900902fe4e647778ff528da59bc9d6905d22a658248c29311276e42e49d78d2f274a4ed47f68d2b22c64e8c8a890692876420c7e68daf1fba4c34731924aaf8b24e40c896009f132624455952f2a6a55f47c4899f12c6479c0ab97c52c2226027c4c9891156443c93893c4a83757dca9790db21ee0644b0055179ea6265c7f193bf292555d6a9790db131a474caba89892bee22ac87b81912c0155d6a9781571312479c86d898d032e54d48e98f53132e57dcaba96112e1a41dca8b957d288e5064a0d8f890322516487b8f8d042656d4aed907f278a165c86397929f1b54bc86d8157131a57dc4c4957523b254d4a8b961110ca474c0cb970d20ee506c0c890f72afa5164a238f8d1f124bbc8f394192a4e44644c1968f132a0f9cab092231e823f349ed859327823bfc7db9444aac3260cb47899507ce53047f1920d13123d4c4cb8fe32b6a1fec3fb97af2ac256aaabac98d23a657dca9781571312479c0cb95351ea6265c7f189812aea482487b910f27965244b8d89832d1e530490695b50ff61fdcbd795ab28825586ab08fdeaaeb57dc7a989971fc65f14b56949321ed5f164c495b51ea6265c1098fe3221e4b84bd79753132a430c4c196d3241a0a2cad554919eae3d7c8738963221e54bc4c491e72a6a3d4c4cb8fe32c5e260ca609387241a5244be295aaac5f443cb1790c5270e55d287bd0f72f714826a97898d032e064493551d3931a474c904819126b94826b20898ea3a7474cb20898ea3a723ec4cf83591312474c904927106f948264c688fb133e48248e994d51f023e3cabe89191d224f14928833121913a4693889889f1f262447d899f06b25ee4938907ea3a7263447d920923a6267c1ac89011f1e3e044c48f53132e443cbdc8e911fca0d4c7658ed11d9e49a40b193bd2c824324109921f056e47a4474903921d1487eb69921f1306405483c9446a77b482447d899f06b2474c88797b92afa4ef415e91eaa4d349a44cf4e91a41223ec4cf898d0352)))) (q (q (ReplayFast.packedGroup 6 0x56d4b06956f0bb2150c78688b71e3e5dac9d592e126be5ebc4c69569218e23f4947946526465544bae8ed32356441c9b08f1929b24da2769d0cb12823b4cac3898d11fa22ac4ce95b5221e4d7c86392e1132a55a4bd792af116e3f24bae91ab24725a4c850816b23de26049118ef32bc15196a3285b523c548e64ca923929ae50e2baed75d110e3f32a6bd641132a48e479291ab1e320f849f894d72aba52d428e51e3a3c6511a947c98d11fa22ac4ce95b52ade22dc947945f124a536479590ff058e265c8f897ab1f0a3d3c8a48f6b1e3259dcba8560dac1a4eaa8dad0cb116e3c7c455910f236a2584bd993ab131a55a447e927326565832939d28f24e639447ba97a6a3b349c445b8f1f1156267488791d9130641e4bbe89970a86450495791f9042640d4a048f711f92474cafb88fb13165174ade861d0c4618a487785970b2254d495196b1284643eca8983ab28bd4766bc590cb221e22ac9af90c7133a5ebc45b956f2d1e47644ca898126b217642ef976b27562634ab483af11fa4284b4191d302d6527c8f7941528ba0fc43b7923909624fc47a69518a6b35904455910f2d1e2654b9d956f133a4d7c9ac90c523de5d2c4c5816b0142509c19e9545058a4bc4875574b8a865d2cb7f8edeaf17432c45b8f1f11562674887978b12c6439c2a19271255e5be4ac091d92d922604b2f968f26be58bc4ca91d11fc6474c8f7898b1d6a5bfc9055581ab023c7c45588b724e25be488792af0a862674a70971b13065a3c9af97af132a431c88c898b25ba16344448fb91f82221c1f09652a233432cb8d898329c244642a190e712c65e2c8e996b91f924744b319545132e51bcab68fb127d2164c055915aa8df432c2a1946f289e4794b088fb1111e22347448981269a164aac0cf1f115622dc93896f9221e4abc2a190e712c65e2c4ce95812e36260cb47935f2f5e265486391591f9247448e0898b278a49ec48f89232c225f8c4c093e9015647ba8e0d2dd28d223e48e0895ca2b3474c47d9158ab035be488788ab255e150c45b90e712c62674b64965f2d1e5ebcac0899523a2474c47d9159931625748e09468adf3432c45b90e712c622ac4ce910f2df25b24b2f968f26be26548e891d321425dac4c656c9a1964e1c4c190792d915be68659535116e22ac887935f2cc65dac86383af2ad25be2a37cfcd1f8251ba728c8d31ca13d667ac91589e3f590486585431e3e3c847378fdb1ebe3d747ac88ab133a443c93892af28c64d7cbd782f305de265486189831e6a432419a833d2bde55144cb91dd23ca3ef4b079419288e55f44c58f012b8a5d4c9e295a11e52247c99794db2da53ca686596412ec23ca4af58f470b5e5a54a54867aa3bb265c83b898123de3ad4ad091dd20d60b3aaf5d0cb2ad2265c9388181229219b4af590152b424ffc8ee8ebd059d3cd62a188ab133a49c4bd7910f255e518c1798995131a17dca344f1fa1965dac9d5898d2ad223f478f4f219e423cd445595b5133945062a192d29e4339bca2e8f210a864b4ab14d629293d402e737900a9e5b1da4796914120155c26865970926a15d3eba7899ca31738247d58e0aa9b71f2c167544f930e43349d5905ea143432c4c585ed0cda23f486390a1289e159c4c385432bf255b445a94db2ed6462a728c98d0cda3942b2fd65f1306267483c91e71e2d597e4c1971b1f56597cada94629e5f590465750cbac82263abbfc9892faa267c4c781572efe432c91e898d284e3cbcadc898b203641e4b3885ed28164cccb099140af4b26244c688c31182262c8e997a51f9245042a89226afab257cbbf56f9931a267cb7c88fd1e3d4b367d592cc9e3f3d7478f57a7af4e262a83dd07b2faa311c8b3939d18a2310c953938917525de2aebd5d71316065c9354eb3a3ce54d475991a7132d3ace93893bb1d6626743be917a9d67479ca9a81571d6626041f3858c9d6749c48f381572a6a430c7599469a8d21632759c29124e2084c16791ef1d664eec4c391e72a6a42fc0ab964d2926262c2f696ff2b2a26349058f532651524e4c396412c02524c4c693cd25aa5eac9a39636ac9b261c0ab9535291a4d44b269296a91354d40ab887310ca4b7290bd217283252249a357a7a3a63f22b64c9832d925c6cbd3965f2c9d3eae4c38989115639147d59661131e4de44c0901b20f24f844c1899504c65cb4ad9948b22065e342a1884b0b2254d49d5976b2896586c4c685ed13164f3c91e96cd127d3eae7d5898f28362624455953f13023bb44c182632b72522cafc898d2ed65e32adcd1e71e2d3bb645593bea837262c7d5941b13125dfc474895f133e499c91e4fab9f562622a0dd41b1dda406ca4695b9132a26044c4907927c1506e4c485431e2d3bb6ada8988a65749c44c44f53832259044c752cda59a26728e9c98723a626247a9899726563bb44ca820f28364a348e7977f05225d14162528d9dda2654a0d932b1ea6265c10791d31312267412e928d058a567448292e121ed3bb68e98eed2fba267448291269ddb57dc7765127a24e340ca0d932b13123d4c4cb928d2bee4b8487b541bac82263a893d1272c82263a893d1272656474c4c48f53132e506cafb89052f4243da893d1272fba26747058989265630dc83c8da923a646bcaa88f53132e476ca4e90751ebe3d5ca848fe3133e3ff448591432276) (ReplayFast.packedGroup 6 0x23f488b90f10ab6167c7be939eabdb57b4a7e50a1ae76267c88b90a0ae7749c4b9d923d221e457c9e2898b21ee4b444c3523dae7639144c34fb393063ecca0f8994ae775cec83c923d284e55a486492c7203649c4a148f552bf2443c9af90c7222e5d1aafcd5f913153d568af8f54ae7754d483c898320365cec4c0921d24e2470c8f39436a43b54d483c8983243a495c88793672546493c4c590df130d4d9e83c8983243a4d9cb9d898120365dfc93191e72a6a163292bd73b130241e44c1901b2efe01044ca921d26ce498c98f858d24ae261aba3c98b21ee5d1c99190649eab417cab4898b21ee3d54a2594491f225e6caa8932321ea232c7b785771f555ceeb9d9179131649c49e2910f23055cee8af934aabaf575c4c451d9a3b22622b14d6291311402e80589889e5b3cb44c44eb39d662622bdcd1d9131142868508988a4af150c4c450f1a3b226228afc8ab13113ade75b8988a0f730dc83d5709ae122622ae3d5c713114e0e9c1915ea917522c4c45065a0ca26227b7cf6f131149c693889889e5f30dc7974f919f222622a7ed4fd13114d9e9b389889f673ecc4c45197a32e2622933d2671311407e80f8988a3cf479c4c450f78bda2622b20c8b71311445e45a8988a58f4b1c4c45079a0f22622b86d70d1311523661b8c3eaf6b30dc62152af8a86262283ad48920ea443c9575075a0ea5ed44c3942720be523488b898ca9135224b2052af931249c49575075a0ea2634bda90c8afab2624bea93bf21ee47b44c150759312267ca4488fd2faa41d493890f124ae55bc49b52579312522493890f124ae5ee2bebc9632f71522689c898329125f5c887973aafaf262489c89871306150ca44921d2fad52264c48987115640f49389366a22f437c4c54e6f931239bc88b5383986e4e0a9ebc98b27ae5222865c8f910ca24fa8f6d21d2add507ea0f910f277e261aa0fd41f23da5e7ca31541fa83e261a8f6d271131144e689c8986a9135224a4691eca273262489c93beaeff48748e15641ac825dfa759ceb3219543268659641219148f6b20923c9edf3dbc86550f7a1ee432abb5d76b2195580686596412c013cbe79793b0a70f4e1c865518ba31649f28c2cf2f2309495e92b90caaec35d848655267a4ce432aab4d5692195442eb20910aa0bf0664865548d8342432aa13d641284d5ed60ab90caa83f262445593beabf357e44c34fab9f56507a884cfab221152261ac899ca0eb0bd44ce4fef84b62672a04c26913394196832898c9e373c6ca0450dfa1be26228afcf2f22be3fbaa4dd49b20e93c0e7978f02aa7b3cbca9e55c7ac82432c4c3854324e2509c9d595c729125ed4a46905f2f564dc286fc54321bd575e4c388b52c82432caeb90c30a8622ac4ce910f24e2518c179899505ea5ebc9af91d91ea63e647cd8fdd2ad25cb4a7f942727563b8c0ae815521a24b744c591d32982568c9e994191f464cfca0a8f41131a164c911838b241a5102aebd6412196150c455899d221e49c4a3182f3132a0bd4bd788b523b23e6c47e891f11f62634864976b2bae5a7c0ae8155066a47944f395a323f9430e45a96412196150c455899d221e49c4a3182f3132a0bd417797af26be47647cc8f9b1fba5cb4a7f8f532ad2509c9d5815d02aa0cc419a90d121864b744c591d32982568c9e99419267e5054ae28f410b2651ec911944122b65b449064f53ac82432c455899d2e5a47647cd8f990a86443c938946305e6265417a935f218e5ebca7e90c92ed605740aa833525ba469c4c591d3278a568c7a991e528324cfca0a9447124a16842c98f251e160f847a44f53a196443c8ec97ab1f323e6cbb594fca3fb590488792711156518c4ce82f526be509ca9a91e727a6261a89cc8b522715eae83b89812f56265c8fe899f24e23d4ca31935f27a75904bd5899720ee26047a9899d24e24f4c10990c323de5f0c4c5816b0142509c19a91dcaf874cc4a7791d8a3fb49c47a99463133a5d3c8fe82132f8648327a9c8ab1c8944e689c8f53131944e6850899f22725e2c4ca88ab133a150c8878931124656d4bd097af255e262c7ac85ed2e9a260ca9592d31ea651a48c69742a14322ac4ce910f2b6a4d7c850964123b2167c2a19189284e24c4b455189a19647642fa8f99231144e67a9913913193d4e86596412f1626547a991932c025dacba0899f1316407c7cd91d8a2735904865978b132a150c89c8f99106e47644cf90451f2e262c809856725a6509c96389232d0d3e5eb2090cb133e5e2c4ca88371f2e3e64455899d0a86443c96681a1278a509c9d596f32a060e044c197192982096c9c78592a08b432cb2088ab133a17b4822898b0ada06849a89426a273432c455899d0a86443c89c90990bea17b48ec8fcd1316267c7f481a106b24eaca10949705de5e6289cd1391246588a89cd0cb0a8655a49d59139219a4b4aa95d0cb2c825e2c4ca8f972a5622ac4ce910f2b6a3accbe5935f2d6e509c863957323a605ac8e891ef22b626049f890770d66557aa95d0cb2c8222ac4ce910f2b6a3accb5b94271156267488795b526be4eec86389972ae654ac8cb5013a196404c8668f1caf1722ac4ce910f05e649c4a3151d9a4e24764bc590c525c22652862d10f11564abc4ce94632f5e43144c1935924de260275bc5431d6d4766865910f11565e2c8ec91b5133a)) (q (ReplayFast.packedGroup 4 0xfc48af910f28c64a8c93390c89f673eccb9d95d7133d5cee8af8fb3221e261c88b97d5132a41d4b9d95352e9e47647cd901f2786262aba7d0f722be443cba7905f20ea39bc4c593c527963fbc1c3944327ad39be88789872faa2654b8495c6ae77432487b52c7a58e31e287bc98d258f4b1c87b89952e76267cbea8e6f2bb2261c95790df1316474c7e4940912ce3cb44609108a81343dc4ca941f13065f544c392af28125e7cbeb9535234e4f444c0970d20ee485c7f551a7930e4abc8d38996afaf5cec4cf90f7132a5f54beb941f13065a3c1cb910aabb343dc4ca95d92fab507c4c1910f22be5a3aaecc98721ee2654a0f89832bb249c4bea90df131658a472252c7ac824b1c81e8986a1ef5cec87b89832b6253bc4c350f7ae7643dcad8898729df41e4a77899f2f724efa87bd73b133e43dc8e99601130e4abc78e915f1096402c7228f87258e5e947d54f1d9e3a261c95790f723da49c485093bb132e465c8d391ef275646640b5839726bd4286b9d9271130e4284737899f11fa580487b91d312c653e48e8893f2196265c439821305220b3c3e593872bda5d84b428397263e3aca78ed73b130e267caeb97d4ac0343dc4c396012e76575c4cf5601ac025f56b9d899f11fa5f5287bd73b133e262c87b866d130e4abc86f8f1d258e) (q (ReplayFast.packedGroup 3 0x5f5493889952bae267c82f93c513163ecc98f95c69f67457c8878fb324e2575c4cf93c5189e262cbea8d03132a260c89c8e19222e462c9639075176e4a9cbe98b0f13064aa4a4d8ba9177e2f7cb0297b522ca54f41f890792c4e551c804946d274e5f94a4693b3275a461485c9383229e36a499892c7130657d483c93f9269e51748e2847707e23c6c5db92a7161e4aa4a4d8ba9177e4024a3693a72fca261c5f492af1d6e478489685b525da2f447975331a58e41e499883f124e22edc6d493152f5255bc4c38be9255e478483d95d11e06219482e971319d633a435886bd236d575e93895d728c743dc4c197d5132a) (ReplayFast.packedGroup 2 0x59044c390f7283e40f480d964713024abc72293bf13064324bb597092a5a5dfa722d641130e43dca0f93bf13064abc4258e452696522480d898124e25dac8df541fac82261c4ca941f13063914938934b13020104a455641ac8241d49389462a0eb43dc83a915f221e5bd419f90c8a0eb43dc8af910f20ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000110002000000000100020002000000000110100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000110002000000000100020002000000000110100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000110002000000000100020002000000000110100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 52, 56, 97, 113, 128, 169, 184, 188, 253] 0x2000000000000000110002000000000100020002000000000110100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
