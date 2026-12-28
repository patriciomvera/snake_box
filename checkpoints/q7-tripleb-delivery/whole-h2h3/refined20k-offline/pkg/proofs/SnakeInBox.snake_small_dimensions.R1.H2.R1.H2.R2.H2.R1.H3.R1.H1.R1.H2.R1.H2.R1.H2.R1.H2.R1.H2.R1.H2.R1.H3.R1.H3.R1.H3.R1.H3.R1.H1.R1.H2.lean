import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x73066)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1111a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1d439833) (leaf 0x122814))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16625c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc53837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2f45089d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11318f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb7d68236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x15226444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x138840))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11a804)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x10416f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b859)) (.fork (leaf 0x1a224446889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4781f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xbcd722e2)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc29833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10ea1b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb1d5c2b6)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224447889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x1422744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb5d64234)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c43786d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x20220438861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x5d03a)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11d88a)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a473869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1a626c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb0d5a2b2)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c48821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12223c46889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f19b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x19a2444688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xb8d6a236)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a25449815) (leaf 0x106605262))) (.fork (.fork (leaf 0xd219431845) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1922a444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb4d62234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a228448889) (leaf 0x130830))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x13a26c4681d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda19422825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4b88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c64869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba35469895)) (.fork (leaf 0x15224444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10615f) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea39471865)) (.fork (leaf 0x1422744d81d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x4e01c)) (.fork (leaf 0x1622b454831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xbbd702de)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c22844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11018f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1722d452895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10e1a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb6d66234)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x16626c49883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x14624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11518f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0x124898))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb8569236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x19226444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb4561234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x10616f) (leaf 0x121812))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16228448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c828))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5702e)) (.fork (leaf 0x1e22c456891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x105177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xb255d2b8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224447889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba1540e815)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x87)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xba56d236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10d18f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10e1f5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb6565234)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1021c437869) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x13625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x20220430841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d479873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x116a2b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6604c)) (.fork (leaf 0x10e1b1) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbf57723a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12689c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0xee1cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0x18628c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb155b2b4)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x105147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462855)) (.fork (leaf 0x15a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb956b236)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc52895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd219431825) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea35469855)) (.fork (leaf 0x11e23445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10c16f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1a22c448889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de3ac678cb)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61cc29833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x105603262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba35469855)) (.fork (leaf 0x19224444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb355f2bc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b899)) (.fork (leaf 0x16224446889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x4f01e)) (.fork (leaf 0x1822c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xbc5712e0)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11218f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de39c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11b806)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xee1d439853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13625c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10d1a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x6b056)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e3018b8b0c090cbe4ab832e836706cc579433f824a052c0f5433d912e2264587412d825a07aa098c13103bd0cc61c28b57070d0cbe4b382b505f90cb64448bb3110d0cae5658af88103020457b857715fd0c7e578879d063d0ca63f58854863f2bc42798a450d490c6e0f582e905f31ff444742f795e6050c20b823a82d724540b5891a85eb050c1d242f3835a2bca176c77105d3226c44a81ea85bf2bec278889b10b10b6e2e98aec85a70d14168c47d08a90b262408ab315ed0b1649282c4858f0afc16081dc858b24a40f542b78bae2bb2157c47d08fe1d5a156c0f301ea07a2154c8b3116e077a153c46f0e510a9615b82b303b90a8e15e82bb03b90a867d18fb28487090c6f5429f848637a214ec2431bcd0a661218de4852f090c6f1420b841633fa14ac20b19f90a4e1058cfa8523082c67c428f841633da0a4c14919e10a360a48cee851705246764289829233aa142c14919d108461088cd284fb084466842778422333a139c211199909c61088cca84df002c661426d846631aa135c23318d109a61198c6684cb08cc6324263842e3122113c227187109861138c36845308a46154237845230a2107cc1b046e083c606425f846e302212dcaeb0cf5095e575851884ab2b9c27d425395d2098a123c6cf0ca21aaa122c6210c462c3a074c0e915dd090e6ef80011bc1090666a865919ad08fe3af87610ec61d940f588ad115e2c3a11dc1a915e508d657886ab16ea1aa2115cc41188608862af8af4843f15d457f4211998e07c4664414999ca339c0a3c1470ce62bdc0a48b00828f2bcc0a38b00841b33545a18cd6841733cc0fc8cf4840f166c57c40d9996632c46428b3d190d033e64d80cf1939002e0058cad19363274102800b046208cc65680d918b631ac63e800b0466085c65680d9195e324c64a8c85190e31e4634823b18b108166378b3b18e1036664e8c9b18a22cc4629400b847e03641198c6d0462317c1158c4f044e30fc1058207041a084410f820500163ec47d78bce8017002c5ee4205840a2faa10fc21f17e908461088c02841b08346094207840e308a105c221186103661198231042e089c1148c81190631bc6388c6b18b631746288c53189630e461580d9041e082c6058c0d180e2fec0558bf881b3306c60a8c1701b208d211fc2330462085c64b8c99190a321c11c8c7d18d6317411dcc4918822cb46214239990e32146378b3718e108de11b8bf703da2fe211bc20b17f508d62f58aee846731840f98c628463085c1158c4c842f08c41198217041e082c60e8c1f182e302c6068c0717f602a45fc4233845230b2118c227187508ae1158229044230ba115c227187908a66128003184d089e61981ef1869088610382171841081e106820718210836108820d1801084610f821117e5087e10f82211f5e3eb45e6422180162f6a10fc20517d1085e103820f181d081e106820717fd0836108820d17e1084610882171f5a3eac5e5421780162f62108c20517cd083e103820b17f9081e106820717dd0836106820f1f563ea45e4420f80162f5a106c20517c9082e1038bed041608347d38fa5178908360058bd2841708145f04207840e082c7d48fa7178d082e0058bd4840f2f8c102cae917bd002e5728bd0801300245b9800a840300245b8800a83ff00245b7800a83fb00245b6800a83f700245b3800a800f00245aa800a800b001458f800683f3001458e800683e7001458d80068007001458c80068003000458b800283e3000458a800283df0004589800283db0004588800283d72bac5738b0a83d32ba45728b0883bf2b9c5758b0683bb2b945748b0483a7002c5718008839f002c5708008838b002c56f80088383002c56e8008834b2b640054199957a002a0cbca75001506264be800a82fb207c0034173903a001a0b8c81b000d05be40b800682db2054003416b9026001a0b2c811000d058e407800682b31f8c00141578fb6000a0aac7cd0015054e34b800682a31a54003414f8d26001a0a6c691000d052e3478006828b1a34003413b8d12001a09bc687000d04d63428006826718fc00141318c7a000a097c639000504b62c48006824b161c00341238b06001a08fc581000d04762be8006823715ec00341198af2001a08bc5410005045629b800681ff14d400340df8a66001a06ec531000d036e2978006817b14b400340bb8a56001a05cc529000d02de2938006816b149400340ab89b2000a054c4d70005023e00384d50009023600384d30009022e00384d10009022600384cd0009021e00384cb0009021600184c30001020e00184bf000101f600184bd000101ee253800880e71244004406f88760022036c439001101ae197800880d309cc002406584e20012031c26f00090186136800480bf09ac0024057848e000202ac245000101461218000809f0904000404b847e0002024c2390011011e0ac8004807f053c002403d829a001201dc11b000100de08c8000806b045c0004033811a0012018c087000900be0368000805b01ac000402b80d20002014c0650009009e02f8004804b00dc000402380660002010c0310001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x2bca28dc6ad15e1146600087e483fb07f453b451783fe2b02254c0051045080610084a8818b031457645158b9e2bb2283c5cd15d9140e2e88aec89ff07cc2c644fd922e2bfa27dc91f15fd096e0a3825a8493000412444f990ba2bea27ac85b15f513960f88120817f02fc57640c981922bb2060c0c115d9030e0618aec818f031c576403983da00e20d7c1af15e50e9e1d38b00875f0ebc58043ad875a2c021d5c3ab1601138e0fc815a887b07f421e41ab83562bca0cac19515e1063e0c78af080cf000c033418b83162bc20c8c19115e1064e0c98af089bf07c4321420984122bda11ec007047913763548af089b71a8c57844d98d562bc226bc85315f513563528af089a7215457d44d190b22bea267c91b15fd133648a8afe89972a0c58144c98e522bd2073c0e715dd03960728aee88af115c58144c78c122bba262c1ef0a8d12de3068aee8967180c57743c38c162bba1dec60515dd09de3c68af884d3181c5774009801212ca114c3bd07862c32022c04515f613e4578420584ee081465d8cbd196632c406c8269040a32ec06c8cb1196632f430c8c9d1942322c1148c6f040e31c2134caed01f6326c6508c8b045231bc04e8c70840b12dc1348c9d193608141348c9b098e12dc2628229191a31cc13284510456098411b848704be30145918c06898f09a464d84b715da321c64584c5045108166428c8b040a08a2262cc6f012e31c2261cea5079e3a9a0c6c18d15e11306050809f03b912fe577822500a6039225ecd350dae34da075c0eb15dd12ee0f6882b0a22137a243c487183109a61348ca486af0d5c7bd44b986ae3de225bc269194d08ae1158c4488a3114462a44b595ea156c25744b190ae2bea257caf50ec61cb2256cd890ece362a255caf50ec21944398413595ea2bdc3b08731026a1d62253cea512563a9a252c6e503aa07ac251c00503d1126e6e2822f1b8512666cb8d991b12362c6be8b531ae9124e728889d1ca512463a88af6891f0bec59a830489172bb40608b33017d106620c8b008913050c1d6444f858e118202ec05d0a2a2bba1d4c88f0756203457f432385d2113c0f541b183622bca168c22f0f661ed45798aef084e016c11d426f828204fc57b826b8f662bca131c92712462c3a11cc2d1160508ce20f816107ed08c641a84eb10a908be57c8231045e1ef457942318f822bba10bc32106462bbc108c5730c05083657d80bd01fe214a105c3a9160105260f684de819f2bec4148a3d10b9032e57a8731172a1cb2051c64f0e51002e1068489041605241138ce3042209ac131800b042e08c41198cc3196233146378239019631c46378cb31962310462180a30b4e2bb2065cc4918ba033c6388c6f196632c46288c530196176c57740cf98d631646348c7f1926033c654426384c631e413780d9191d09ae13780d904d6324c655800b198912266808d0a841b347c68e84891a1a08346874489844e337c146829504fb3404684422784fa12241348cab044e09ac64a4489998209a46528c9b193a32fc6598b3f196109a61138c91191e08e4114c20f18e9089e107826318f5083e13484890916089c1148487041d122e1158c468913114462b4487890e2bbc60a8515182d121e60a805d182d120e6e880071ba5120670580051c1911fe70c8afb105a386a1b8c37115de3b7c1938ee086e33b7c1b88ee088ef3d2c1f88f4c88df3e4c1008f9484db3e6c0048f9c84d7098c63f826d08a208c462d426384d611bc115826288df114462c422b9882310c115807915d911b657f8dfd101a37fa22ecaf5150e116e32b872888b304e40db81b088a72bcc0dd804d05e51146628808118a506b66588cb30c6618b40f541a99c96397c7308e511ca639145af8e3c807b2bcc0d4803d0359113e3f8885c889b2bec42b885d09e2058c0f5444b88da29e422f44478ec61d8417444438a9e154c2aa8aed08d60c3c12682d882db2244445816d0a1207aa220ca51147628da21fc72f15e910ee4148a3d146d10e657b8aef0ace1814092875687833cbc1e08f30886f2bcc3628431022a07aa21ac42f0ee60cf2219c72715e910c657983db026e1b12217c7770ef60ba2216caf30f8619ac1ed442b88b62c0a211c7b90c0510864c6898f03bd10763538af0883720a457d44118c2607aa206c5d515d9102e41b883b03bd102604a8aee80bb145c02e8af287fb0edc1dc81e887f70dc457743f995de181c08d8602808f2c0401f804707550fc65238afa87cb04a419843db8d862bca1ecc3af168a0ea21ebc5510b9d0f4637986ef161d0f3e49d893503d50f363b78b0e878b246457f43bf906221521d1cd3b1aa10e862b3875681db03b4577439f8f1a2be20acc33502b10e7648f8b8912390e6e57981b3168a0bca1cbc33d10ad0e567af81fd1ec10e4619d845e871f2bbc11280ee85ff03bc577421f85fe2d8417d40818102087c57743879cea3a2a0fdceed03f63bba1b9cf8106e50e164b98afe86ff0d1422a437996c611721bbc75b15ed0dd619d845686a30d447c5437386a23e221b8c97915fd0566235845e82630564098436f95e21e741b3caf10d4e0514352436395422c3a1aecbc3146d0d6e36886d5161d0d6679783bb1e610d5e7ba84731eed0d5657d88551766214a1a9c937161d0d467c281ff1f0d0d1e1a38aee869f2bbc2db85c10c11)) (q (ReplayFast.packedGroup 6 0x13d2067cafb0fee033a087c55303bd042e6598cb10216043c0f4467b89be077a33cc14d087d19de210843a8ceb1d9458746739d3a3aca338ceb31d8d19be1908aee8baf01642eb466d817a02d41de466989f60b14267466780de2c32331c2e903d61ff444844fb95fe2e242b584fa8cbf0c3c17e465d8fe6134206dc4d501b6136232dcb910839194e7938f368c9b0c84247464585ce07a2321cf5508523d5a320c48106e20d4424d827d06e609b231fc3b3161902ee05d80ff077918f640187ed131a146231dc76303d518e63b184fe8c1b1834580463586022d6c17e46238c462eb431a4637948a12c231ac50b14c62232318ca450c5f12c45d384d08c47142c531888a82d7154c262412d95fe2bbc2b984cf02d604b426346218ec6149a30ecafb05d207ac3f980ce8c37156c47c460d8766103c1d6460b8ec615ac293460995de25cc30444fb95fe0b140f587fd09f5182657785730a2612ca2facaed15f613bc25885f501fe2e0420646078a9e131208ac4f10962045420e460594820912301caf70cca1d8429845ff95f628f43fb85fb89a6037427c45f995de18442b484c684670ffc11945f795da25842798aed0aba1e9428a45f581fe037428141238992048c21f40998132026c0ee45ef8132026c1a545ed8292077a0cac1db03b2173a0c7caf1031e2d040ca45cb85d21db42e545eb8ace184430745e989d2052221bc8871116059421b45e789d605221a6c9a516060d3458045e395da156430882da8bc31954295432386462bea110c22115d9175e020809b02be00e20acc159160513960ed81d903b904f609e84e486970d2c1a481dc8317062c5a4818c8bab06dc0dd81e88ba711ac23043d987b22c022e8c59d0989173e13f828103b917364c8899303bd172e19e876905d1172640185188b832bb40648b2b018516de03b80c485333c0476a82988b673aac75f45ad9cfe3a6a2c9ce7f1d29163e72b8e6c84c3098472045419c5a3902241ce2d1c8d11fe241847e8a7f363c6d1453d9b1e36a229dc4771af114e66b18d788a3b358c6bf446f88de3542138c2711a5911b66898d2c852f09c469342899a26349a130c46d04c20a2414b8df488db11b47174261894a09842a08dba894b123429f8da4891b121c29e8d90890f11dc29d8d7a88ef11dc29c8d6488ef11bc2438d5288df0a3c23b8d3c851f09c41478d2884e30a141388d1488a31b740e684a4872b2ad4340428d95aa1472133c48d04cd083e107828c846f083c650823708de32e2142c20f050a11446514357872a0d5a25cc3950971120624084b88b1b3cb479e458b9e563cf22c4cf2d1e75161e7958f3a8b0b3c2478d45839e123c622c0cecb053d15fe7518eb88afb3a8475c457b9d463ada2bccea11d6d15de73a8e8c8aeb393473145619c9e398a2afce4f1cc915561498e38848736bc121454d9b62090a2a4cd871b35151e6c28d9a8a8b361c6ce400b8016352214ac00b1a8d0a366508284841f0a341078c76851b31cc646426d9f1a09b213ecf8d1f2108161028d3084bf0814697400b840a002c699422784be345a102c54504fa0a541468205044e33822a2c25f1a35150e12f8d1884db3e3c13643519f060d421abcf7306ad12e67b8835689373db425c43959e920e52240cf470729110e7a2844286e33d0c221429f9dba0a7a14ecedb053907ee76c81fb06e23b9a0fdc1fb1de90a4e6fd8292852337e4148428b9bee0a2a23fcdf3051111b614b847f090237c42368e0089031204707447f88fe3872121cdc1048509ce6df827284cb36f413244839b72098214bc541052e120c6db849b1b8d120e2418dd48a83368429fcd8d0a7b35dc29dcd610a73353c243cd3908ef3494147c2711a210a1665b823684e311bc23b828f050a336465a827088ef3404681446f993e11466398c888457301c11542a1980a08aa136c2a104da11bc7cc426d84da3e82150c2a108a211bc7cb445184da3e7a1cac3951eba11dc7a94395872a3d9a221c4431eb611dc7a84443872a3d9214fc29f06e23baa14fc1fb1df10a7614e83711dd10a760fd8ef685330a641b88ee4853307ec779429385260a642368e088533120470b429388fe3892148c291052611b4703429389023852148c47f1c450a2e145829108da3812148c4811c250a2e23f8e2085130a24145846d1c050a2e2408e10851311fc70f424384860a2424d8dce8513120c6ee4273853e09cc24d8dcc84e7120c6ed4265853a099424d8dca84cb120c6ec42618532098424d8dc884c3120c6eb425f84be0a4c1028cdd0515097e6808d06846f08dc148828904e6336a11bcd011a0908ae13284510456098411b825f090d0fee4ba8afe82c72bec17481eb10b6058c44643e588fa2c02090c1f102ce04f4090432787ca0c9c1fd43e592920c0219cc1f10672049c090407f857e110a038c1ef012201fc0384391960611ac1c843d787720f92169caed0b2a0f5a123c24715e103be1698b0280531b740e68cb31962187c30c84a502162bb2013caef0052009c077453795da17445c182b68a6b2bd43988b850e5d056e0fc83b9027206dc094815a82d705ac57f45338d8a2bca22ac4551605117e22f8b02874b0e9458045318eb22bda297c75515ed14b63968af48a571cac57a45298e622bd2293c75715ed14963a98af68a47001c3eb45218d92) (q (ReplayFast.packedGroup 6 0x31a159c27505661b8239ec9610f9d191e3238af48d0b1e5c342429795f21ee414b46f982ce1cf231ec6f915e9174619b86e08ac720c431e44898e0e154c2e8423184622bea1e3cb0108fa1222029c0530f450f067978f3107820f1a2a5c7010a96158c262462f8c5e2bea3ebc7050c96137a236c48d08d916de2db8aec8fab29140b747d392e62bba3e8c24903b91f3e2ae87f7152a23e23e6c64b09910e761ce8afe8f971fdc57d47c99d8e0a723e3c51307b51f160ef866b0dfe1eea3e0c34b0db51efe20183b3071118863108b028e072bcc3d984368c4322d454487030c411ef60b781ea89cf2bc427386428f77193c26f46478c8e1d8429444e187060e2409583f109a90d061a0834303b910ce57a843309910c1e2708148840f0c84183409d813a081c57647b18a86160a3d1c09302be1c4a3a9c28f0eaa0e8c3518d208da73abc0fdc7531d8607ea364c6d30d911e6e388870f03bd1e360a881ea85d73a941758ea68203007400d8cb31962042c0808aed0c322bba3c2c7b515dd19c674e867105391e062498afa8b6739445af8e52853316cc14c477f8a26222a3bdc527172e14ba303c7010ae2181a3a0c74115d91de6154816a88672e742194777905a2bea3a5caf71ae612b439ccd7d1b2519fe57884f30e7119065768c870c81116622c8af280bf0e9402f83ac85a32bd43d284aa825b2bdc33f813b025909be13782d08933366424c8d731af90f1e1e38b0c8cb336243a58d8a825704ac32c8af08123024404981dc8eeb1d4478a47739602105c1d247719602105c1d643c987922c02073c0e51666039a3b7c7b5092108863cb855d0a2901e603c82208edb105c579476995e606bc59281b08d4f20241d744a9942212a2074c0e915e91a26112823a8d0b2bb43ca879b15e2010c061445d95e204ac0c840e98e121172018c0e9006203920eace3d1cb639742498e290a81073669a8d37039a07540f444118c221042134c147041503e6289826881ef03dc07c8b0c8c872bc432b8a3f09a90dd6581846b06e9190606c828502e6326a152c2a50cbd179e2cf850f0bcd18e65798139036e06ba2cdc09515da081c13b409784ee166c04b8aec88df18e40f542978b2209da120c2411a422bb43538c87052e2bcc1d1872108dd089e1208d2315e62bc468786a3044e34ac69f42a185421a222c0c2a10c81150e34285808533190c342829883f71a140fd448d8482150a23fc68708fd0a2e343828a84570904115848d1b510a4634382908aab1a1c2aa425f8482097a3adc241044d09c6115824104e10816120820484c308ac120868704c114ee120822b0a75121e120822b090d1d661158241052d1296120822b09491d5e1158241091a368a3aac241045611ba147c24104560a3a142c24104560a1206cc2410456036223bc241045611dc6bf4481854212021abc2a106ad12e615084b888870a84221437185420dc22c2c6430b09160e3218582853b1a1414e429f8d0a3b3414f47538c863c123a8c6431e0d1d3e2ca859703bd1d3624c8d5d1acd1d2e3be877903d51d261fa8f3e8e8b2bd437e87438ec6032a3a0c0c71642031239ec417027e08ea30cccb30c3232c239dcaf109ce1ce63d284d48e6b08ac120828f074611bc25e8d228e6339147138e308e5f209441581de8e5b127c5818acb15f11cae4148a3687970f2c58047278f2a2bd214ac3fb12da087a005c241052a1cac69086ed0e4e002a395c25f00151bb63518d0c8c873bec1a68efc8483335466b864304822bd2321c12b15e10a865808f570c861bb2115cafb04561a9c57684f705411a167688ecf0d0a1ca636c8aec8e4f089c1024725882a0fda390c4bd1a1d1c7e50d8a1903d51c76446843105d105ce65980fb196105960b9816509f9182e3058af68e372a9c559845e8e330b3c16b80c48e2b2bc40ef864b01b51c4e02080388e1b02e406f83bc8df7192c26a40ab815602a4259467f898e02dc259462196062a9c33f461795ee159c31046158c2a185c58746f98dc62e042f046f795e6298c28984368de72bbc3088567098d1bbe20b83f68ddb298c57945e195ea1d842f046e395ea1d8432a843e8dc3093436d46df94c6144c443416f896205bc269414b8992052c29646db84ba092236cc96715f51b5607f80dd0a0d0d1e5778573068d197657d82e90cba07aa367cafb05d207ac3f984f88cfb19f427c446188fa1182123caf10d9e19441238b790a351b2e08e812507791b2636781ea8d8f3cdc79c83591e3a3c8a362c6571381046608f811907791b0e7918f328d6b34d40e48d368d63051c29846ad897a348c14446ab95ea1d8c2ad823688e311c410043a19d063a64757423795ea14ac5c8852c841f2bdc17484470741036610780d9046d1aa601582d88d4f0a84022822a8d4b34d43768d368d4734d40df8d368d432bc40f485d50086063a34dc6630c47226c311465b8cb6137234ccd5f1acd14865798af70cca14840a783768d2f2bcc57b86650a62053c29046958aa614440ef4693880610f209dc52702761242214c42915e51a4613d827503b91a3e4458bad11191a36284888a8d1734d436e8d368d132c0478f83590b0e3c9c79b86408d0f37b41288dee8cd319a457f46859d9e0c64768463f876a18fa341c7f713811a066c487791b1519fe5e184ca8ceb1d7c33a467d96f2) (ReplayFast.packedGroup 6 0x21963fb8a3d10c910be02982c6827b076409e42ed885e0bb2280c28d0a0115be0ef84898ade1222432c655138121762a0858e81cf039c577485b96060ad440f445b95ea2a5422d42159b1208546c5453795962be2263caef12e615cc26344ed89da184c29b484995e213cc5228366908b0c3c2fb8afa8e23228c44444c58e22131241ecacf15f11fbe57a8a950def195c21943db9a420f6c57944fb8aba028e54a80a288df0e7427d82c508dd1bce33587ba898b15c426243db8eae0f6a372c5110f4517263f7898d0b911b763f785c889ef13dc4b087f709a514165658af8896f2b2c57c43db87461c843a941338dba1b940f540df95de037c09983da860f02340458411096e2df437941178a0a0c1c0ef40df95de25cc57985130966045c20586f6816f02dc06f8532864718bc27783228def2bcc289897307f21bda130c2610b1d20b609581928f3f22345be889084d709ac57c44639606118c23a845e89371d8c3b08675114207aa1b9c49b06e51db62318467161909ae565826a8eb3211441e42a190920a4c1504753908a20b43a94241905a21141204735908a20b439a467990920a822c0c8490b01163e33c858e845720b4422822a8aef19e42bb43878cf20e1a138c82d04e10986416884504c114ee41688450a75121e4168845090d1d5e4168758894b20b442284a48eab20b442287568c8320b44228754851f20b414740d9905a03621d1c845074511de422882d08ed002e422800b1ab235c21a8c84906a10dce42483728c0f19e47384435908a355a1f6c8451aa90fa633c8e7287bf13a425d426b960610d41f383df07d60fa43ef8aff11621e7c57b83ed15ea1e5c2ae86fd0c0e1d843b18afb105209ac04e864107f6198c311876d160109ae5808277082e09aa42ac9730a12198a3cfc43516060b0c1f4881e8e4b0ba4347460781961e7a21acaff10aa10d4581885b056910d65808af716060f9c1ef83e9082e2bcc21a85ed88d60ad41c4838d08bd10d657a86fd0aba1e5c54a84c90c9e1d3c303840b0bd90fb61f383df07d60fb41f4872516010bb621a82ed0679216e58183e9103d2166581845f16a2115a42bc2fd16720c1231dc7610c751e7e296853508e61e7a42acaff106e200c57d87eb14621462429c9730dbd211e26082fa8e3f0b1c22b45ed83be1d3c28888470bd90f261e481f30e3d21460038b0c8a7b14f4132484f869a0e92426c5b31c7921265808f7d090a3dfa33cce67057239a216dcd8309310ade16d8b77056d19be04e85910cde087a0a9c1530cf108563b3821515ed083657d820d01fe2ed427a433f89920cfc296484789d22bea09ec127027921166a587cf1a991d3657b8d751b021d32421cb0308d60ad422b43759606127415a8374905f020c288882e90332c0c40c845490831dd4793453f8a7e11fa41fc593053120f641684bd15e207340808752842736241098d8a86070c0c5ae830090770c8404a8302907320b45778c9d02e60a3a417c40b0d1d190616182fa850b20b41428640905b31bc04e8c70904b35a46be88008f9f1f3c57c48238a2625cc44948218f4e392240fc46b06760dd45a8845e903b0c3c04a8300903720c441a81de90332da421547078e0a1c1c0ef4285850a036430c8c9c902f059c0b482c68d0f2bb407a880e8ab309946c98da684d30ff41344339895e1562170c127070100ce16c803305c105060a0833884cb1a1c132447f8d0e11fa139c68704e51536343854c84871a1c12142618d0e098240ac82915f5204e23284690aa120462348200901f2bb402185c08763050c1d8480d89e62bc21edcaf30a260f6a3ddc98f0f751a666cb8499095a1a6234bcaf5088e14d21e5cafb05d20c8c278862e87930f241e581e88a432bdc2908b890d2d202e57b87b30f36077c33583768deb34d437a8d36873b2bfc3fe8925073920263408af4900f2bcc28987b90861201672888a71ca520066ca8d5d0a711e3606d878d09b1182630487c315dd1ffe28d87f996f213623cfc381025704ac57a47918f221e7c58747e9800a07aa3f3c7df05e91f96580842705e9178e5658af8881b2bb42068b750bc51f8e3b2852e8d0f36d410e8db2840b1a1c10287e11a5508161028d428fc334d469b8d23169e34823efc429160117a62cb85e88fbb1274385c2b50cbd187e30f862503d50dfe37e87090e162bdc581847d056a12741bf47db95e21e5432147d98a8a097444342f5960211f417a47cf8e162bd23e2c59d0b3e077a2a8c1bd03722c32262c55109891f065878765151e14b2266caff099a2ee427e47bd87f625b4182475192a21ddc17e47139d661f243ba46fb9a1e11b45788d3f1a821a8c308cd21051116161908691043d15660a581ea8a931ed42c884c686a724bc1a94545901a2bfa206c40d15d9145608f87bc881b1564308840c868f2bbc4b983468a0715242a28d891b1636046ba8b531ae5047e281811f0a29160e54a8af480731c4c57881ed0072077c02286fa8a87150c2c2429f853e1612145c29f0b050996132828a84bf097c6a14687840a35122c2c7510b090a4e3a88f1685230a4434382931c751ea61488e368f4f0a4471a429d9d920a72242caff1566121457b442994da10a210ec7a715ea1ea410e8aec8f4f2bc43d38af48f4710843e2477980221f02370c0850ef1024657680f50122)))) (q (q (ReplayFast.packedGroup 6 0xc3c15a88f3056a0c3c2098407082a2be457984190eee0f740ca861b08c22bd41bf843715de025446f82cf07f615743cb814a91e7215c4798aee91eb144c1fc414b8296145a479c829086f2bcc3dc89730a2610da408c5110bd11c6638c8695022e127c57f8af715e620441f5870a91db182c28b4811813a02543044719822e09ac576429d9d5e0a72103c095040d1bfe3d48e4880e3076c038469b8aba1e5c0a54695959e2be230dc21b1021163e57b86650ec21a5228ec9290c35145e17486630a161a3a24ccb8906ed122e37e863b0a6911be28e882488bb1b8c2f0821d00f2122a218c21d035103be0ec80ee87bf076c077427d8dfa18ec399426d84fa09b2131c45d099106a657c86fd0f6609da08bc49f16022be4565811715ee11f415a8158816f02dc0f5411795f62be451e8aff0fbe23cc51b898d131e0f7c57d88ed092638f4578849f15fe2c0451e8af915922b2c5628acf11e61f7c51b834d131a263c47a8d9f1ed63aec2538f3f1a1e1d6c102800b012a2bd437e84ad08621a8c207842504c6348c69588a51ada140c15a8e8f1aba045c6b38c8711c6360c24c828510b2229c2d98d730e960a4429c88710aea14fc3d48e33035239141f488910af2207c74e8eb30f920a7c15081fb1d5e3a64742858f1c4e15021efcaef0ae61ed43e289730966143c210848915e9098e57a849f15fe2bec51e8af915922b1456788f30fbe28dc1a6898d131e23d404a88ed07be11bc37e8a950bc21d8437185530f1e077c37f8899067a098c550851688df0ad446f83fb08dd145e50b85168d2b0ddc5c4860288631bf454a809515e61ecc1ef82b511be0fec23785e10d2a10c2237c6230d3619a42ad87450e3611bc10e80fb0e310f7e262874f07be077a476c49f15fe2c0457d8a3d15f223cc3ef8a37131a263c47a842715e62bd44768acf0642237a476caef091223b247bc74b10e1187e659861f196123d657684c50e9e077c1108af491e720a457d40ab95de15cc4b980ab10d10886576896109d20882478c55b09ff15ac27f48ef96d6115a27dcaf50e0a1e5c27d48ed95de182415b859f0f8a102c21086dc91d3263436e48e781b20a1464e8c8711cb1e5c14b48e388d20b3a402c0d905111f06724870f9cbe10d22e4ce8f0b25045e2628af5152a15743cb811689530b1c11c41178dc6028c296840b0ebe17240ef811706720b143fe87f511f2256c3e0849b095110be04a842f05f9198631d852a81472bd438280a28c93263c38786490cc2137a3e1c8910c0e20142a086590a7d0d1e57785130f860d1a16bce27105d0b3e57682cf05ae119407b87408fa3014c3e848bf8d1e02d43174893888e0cf45478aa10a2d074669a81d11a6d20be2418493112120b618e863e8db7086431f44c58b2a13122bbc8931a6904ce69a81331a6d153615f86da822f165c03e8116860f0c1c57742918a9a0a42121c243052115562a6855486a3090c2aa427d86a209f21f4c3e90aed207e1f48e88886b0fa4743425f84be10d2102c205086909ce6d6827287db35041f6446f88de2bfa270c38309c10a8e1518b0286470c8c57d4107820e2be211bc23710591f4e4a983fb12c625841808aed012a1f4a3bcc8bf15f113b62768aec8dbb22cc36e466f8b3219ba37fc07d105d1bce40f8b028a93152457746e180fa1b821a1c00f0ef10cde199816107fe1bba141c777050504f61a1813c8403125410042b78dfe1bca106c2b715d902f605e820c85670cdc15945e79056179a37cc6f915e5094e2a2825291c3010c07a81bb009a019a1a0c3410545237e15a881c917332cc65888b90215237615a830f0c691e1604a878504ed1dbe5768961044213a4383475595ee15cc3b740a381462bd20b5c57102d511fe0af815d03b90f563aa847e87a70f541e981e891b7367c43842c185820b1c1a0813c8acb15940b548bb9b2614f2412c8bb104909967478e98845708ac132422184422bb245fc6fd117d0a8e23582a310b1234e1a088588e7b0b1439e48cb87461472464c0450319064e0c98b210321089e11383ec8df71bec1f646079cba181a463c9bb136628da462c7750cf11db631f876c917722ec6c948c38f9223060fd829f054122367598e4510031f2472d829f10020a823b6c76d07051ebe6598103196100a61d180291a6d0e266598cb1111a042a1c1c38916820e0a233c7af04ed080620284670622086c10041078b3222fa082ccb1020a041a45fc79704ed22f65658b028f831f0457a48bb895a35d2014cd0f00522bc245cc0050c3d18666428aed1a1e2bc45778c9b0c321d4a09ec15d0279200630383a1874207ea340cd751a1e2bc46c988010d0206b43a948a185263c9a12bc05d04ad1d666428d0f11420e8c00287588b67343c5788af31a461a8c44141d58c0e16cc0ea48af9c8a2242089ccb3022632c2014c3a30ea600a469a48ad9d663a0c3e48e99053e1b4c15048a79b5609ca452cd3f07d922866428aed1a1e2bc41d187530d1606b2449c4511a6d224672d8606911b07e430f488385120e8a440c04509a50c8e4b0832290f715fc75987b10f92194a43bc3a31ad121ce1d18538860f159c18348719b4e0992083c10716191296252847e8ca7161c3ba86530b010c8e174832290db13bc25843c99e5e0f2479848698f8a077c2878148905b14b4295821d1059) (ReplayFast.packedGroup 6 0xd7c025814b16010d7e1fb835f078d0d9e576879d0b22258427984ed081a0d9c0f58a3502dd0f7e095812081771fac05d851887872bd432884d9029e14d20b2caf515ee1e541e1809d11b900e657a83df1462045c1618afb148a2bfc45b88b315ea1e54025803915fe045c13c823311660b0c57d8a4515ea1e541e18aff0ae62bd437e811715f609e424783fb0f2a02743e286350fae192c189853501b6122c39f87f102ca28d4237403995ee00e458043df95da16442fb8afa82970d0c1ef814a807309e41a180ef07be02640ee814b00710f0e37e87b504ed0ebe39d81de86cb0f0c5c783bc846308f458641c392c213cc1aa41699602050c3b8412d838607a2025c04b15962c0a025c2790676127402540bb8a8a1f9203fc44300a32c0478f83590d85012e567825115f629140258afb12c213cc51a84d280972bb405d8a3115da01441e98aef00022bec57f8af50096192c2f383dc8097012c0008afb04662bd43ca84d509d61c1c29a8169099201fc0ef84df0fca000457a870700a20f4c5778af70e7e04b205dc4cf15de2bd4128841f089a192c05d881707ee0d841e38a31075d02ee57a844d0c96107c1e9848f07f602ec565885a817728c457d8aff04a22bdc37e87b50ae608c445988310a3202ec2a282c906ca1c6a26ec7050f99133e19088de875f2bec57f82c30f2a2bdc37e87b5075e167c13b43af95ee1bf4244881b07ba14642a286a707560b240a3875486cb0d941d7444d95f608cc57f8af50f2a094420f80db09aa13ac22682c3102e0fdc1b084d7106228c457a8519078e1fec2458af6889b28c422688dd013214dc0778b00889b2bec57a87950466135427580db15fe094457b86fd091614d4267808d011e2bfc57b8573091e0fec0f884df01321cfc31a8165099a0c4c51a844c899f08c41548831099d135e161848907ba07c416380990073016401c44cf8ff614621eec2a90add08c63e287950dfa15cc3c286e10c6a077c189823082d301441e98aef15fe2bd42398a8907ba117c164812c829705a40a5446f8cfa2bea21cc1470d7208ea219c5250a5e2e8457b43d384f21932097c7cf04ed04b613c849d067608cc247832115ee0fec57f8573099a1d543da813b15f6094452280bb07a604bc096887d0ffa10e40f5412d8cda1c3426e40bb899e2bec57f812d02760274162863509e202ec18984d687a72bec2f382a8876311f41d842739ace1ce4438422188da229435683ec84231ed410841678642211a0a5c16703b904c66ae8d6708de2bd208bc49f15962c0a082cd9304e5040e6598cb1020604041e9810480db01b457b874b15e901b6473822115f62bfc08b88b70fbe23b41f88af9146e2bdc57a86fd02622bfc08b88b50fbe23b411083f115f228dc1a6862105862bc40a58b0108c6109457b8af50dfa2bec20288b711662b1456488b1177201b421989ad135226cc290809501ee1c645868551000e0864111823d11261d9c06788cd0a5510ce57f81170c422bc458088b50bd904c6576888112c21e5c2ae81310d2e10cc46884f88f831e9c3e041178fbe23b411083f11602188408b8af106ba17b2280c50104ad160e044865504f910a651e8829146d08862c1842915da23cc57c8af509f62bfc45982a90e9e088457d48cf8db2215c57745838c4223cc5408b010b0522065768597044110a62148afa8bff16443bc4521931e02ac210442995f22bdc21486fd15e910a63ef8af911da23cc47a8af711f62bfc45988b70cee10ec4c780ab029618845808335150210a457a8af115ee2a5404a8a3d0fee109420782c31102233c2ff80cf112a23641878521067223fe10e85c08a43238c30d852108bd02ae57787b5015523ee4148afa9103220446748f98f5614c247ac62111e62c04540858291e72c04310811715f22b2c2c148ed8296105c58048e790522bea310caf715ea188457f489f95da321c41c46a1802e005400c86a09017397c1f447cb8a7e12b457a47bd892638a23a5c49f0c422bfa38ec7cb09a51c4e3fb885e8297052c580456d9c7a124c42e414b8e26127c0a5452188ea03da24dc89f093510a657d87f712c22bec51e8a3709a613a421044158e9e1de20a5caf5082a052c38982c315e62bdc57c87b305360aac57f88b105f6123c04e877915d9105657c8af7082a1bf457a441595f620a457c8af315ee1ecc214814b15ea2bfc45988b70a4215b44868b891212145c1968763082915b65798af70ada182c483890b0e3a1244288866b05511c66185831d06011c4e0a58b03116a2bfa34dcafb12c213a41aa46959ace1d2a0a5cb0115e21a54581814b093e17b234acacb15f10c8e57d8829064519e64018852886f3c2c2bd8e9f086d17b619a82b508d605641c683828b070cd42f6454d84ea153221bc7b1086d15b62c788ec88c3159c1bb402995de326c01444378e2619e21e2c4cf175a0f1220ccaf90f2e16640d444158a22202a209c8e715f1101e3e7870908a90f9e34d8af4828307640a043dd88e62a2442c42cf95ee1ecc37e858e822f045c0a584171601052e08b83e7029509ae2b684b28297045c0a5826b15d904160828cb282972c0424f81170e321a5457c8aff15e6052c18782cf08fa065415a85d2859f0ad438588570f7a027457787b911e9052e08b84150d2a1c642c18af1093e2be457f8afb0832)) (q (ReplayFast.packedGroup 6 0x77a424cc870b4507de6cf88a683cb07dc0f28d750e73362439c41318262367c43846a78d221a9a407c01d003e006423587348daf075c36b8af0821b0864086880e85971a1416587408fab2bec27987d4908f2be43da82768a2b2bec4198af115f6291428a483b9b02365a3f9ca13142e2c3a206ca450819198657a87f3135e19822ecce3d092622ba28acaed15f6255c2798849022a145229eca630a7910462ae85d8841b104410646158cae343a106c79704190b967528ea705ca214430a4203828e080c3aa47f18fe22bca41bc1df0fda1b72110c22115e120d65658b02904b1e5c34c481783d618ec2b5875c8ff72bdc3da857302751fe6579805b15e604fc3f8c427047512a603c8528846b2c0c23e8378839712a458141c7838e154458681cb04691fae32b86ae8faf185475347c78426128c32c432992c20ca229ec7c715e508362ab820c844313cc26a40cd8b46357429c8285044204c457a853d019a085432c80050259137626e8af486cf2bd43ca8366816f201c05b472f83be1cbc40844519a6e34d46c48d8b042a1df422847cd8f6a2be23b5ce4511221dac729453195de25cc108411d8a62047424841c383862bea3e1c4ad0cb22bdc001821303d11e3631d82c511e207aa3c2cacf15f11a5657a8d5d0d291b2657f87fd09990f161e28afe8cb72bc4364865a8e7b130c001850c85530aa439e477b8c16198a322c30f00ed0f5e1eb86448ee7294452f86748ee30a0402944f5975213d234ccaf50aae1d12346c89b0d19193615a849d0c9916067418e9f0afe1ec42c386990b011dae44887c3114639423a6c1fb0b931724758474b8dba155c1744749906e23a2215cb0311de10aa39ac3350c8b07a41fe86448ddf0ffc1eb407795da0ab403b81e88dbb2bec36e84f88c83058437743db850a0f6a2d1c7350ea62bc2242c485160111de046808b02e6187c577425f84be34d4102875b1a1e34345a68d3688bb02742d1425595da011412a421b8772086a115c63d08b9033623b822a804f033401344778c8211da2c1cacb15f10f0e1e18af0822b04545784415882a2be2047c08f0b05122e2458af48e7702743c24729952a2192204c96d08111c9e19a8b0081d31c9c074447b838211ea0e6c1cd160108461088aee8c37239457c4317862e186a0b5c8b702d503be0778b028acb22dc2b24455959e2be21bccb0306f2115215ec77b15ed01c615e807089332bdc24c853086cb0d9457745d784f6175a2a6c3490a99131645b84c4891322dc244432786260c9a286c50d1d49088611086fa8db7006400a812c8d972c0419a83c6815702ac0ef428787f21b2c3c1878b0a59099e133828680af015402b83a488973c2c462418b83162bc2116c22d08950b5e16b8afa8c4307e426143db87b618822dbc2510705086e57683b7055a16dc10d86da8c97173c3ee4233867608ca1b7caf1148a13cc1b7418795e229140c3441f95e21e5457d8313061e2bb432584f30e9e107c2584725861a0c242a8463f861a0c2431f440987f625cc20483028c8b093c1c1450d9d4e0bac322442395de14342cf84228cff179410644af895e2bd22dbc80f0b6e0ff2325caf1030f192c33f418395de0c8402d803081a3061c0c180c0804f03cc06980d701aa034401343f39e7e0fcc3a4865e87c33cfc1f183e10cbd1c3653187248e0b0c3c03a82d88def05ec19846f195f60ba4414886d0c391b86174879e8dbb2ddc26841c78372071c11a46c38ad613f2257c557095d17fe41a85e8844717fc57c40fd844603f411e46b9969206aa35ac33516011ab634780a90c5d1a9e187883a896712cc07d860e89971c2454384ca80e301d403840e980f203a234fc11715f11a6679b8f270eea1f2433ec2651d690d9e1b38af48c9b11cc54388588c4334845798af11a1a12f44414027807a0bcc01381e88c2b24c449c8b0e859701e42644091859602422f6c0790e4e132220fc11f05d104e657985d503d204e43b4407780ee1d0218ac0750e8108fe091815303d5042620f88a9047d02fe5768077062a042405f456f9ace1d346c186988adb2bd43d286f68a5f1ddc419821e85f7027417d452592c62bea290c40b10d1146e095821d008a1a7c0c64477850a123469588a51ad211dc4128af48a3313cc52686ae840f0c3c10341b195e606c402f85d489e32bbc30a8548821f193c08744ed8e5e1b721eacd7507a9064e0c98af089af0c9418e8550899f093c2ea449795de32740b9875688f71dac2e544719c4e15b21adc4b906e6045c136404b95e20d6c02587910ff1012e578835b00950c4e1898728839b0d143b9412d9a6a34dc0e68af1097a2bcc35a812c88df1014238444d84f219ba21ccf1f1e263c8c79c84b904da0dcc0288442883f19d4455823e881b13cc20e44078db2215a1e9c49d07a50fde37e8af7092e11ec20343df8ca209f21cbcafb10520e5a164c22f087108b61648afe801308b400443678aa6116a1afc7950cae13620b2c78d0297156c13e4115822a2bea05dc6f10da21da201cc03915962c0a025c7910a3500e656782b504f200e4577811706420bec04e83d315ea17dc57d403995960cec13c811715f62914119836715ea1e5413c811704662bfc57d8a45007228d4518816500960afc40b80bb09ae07b427582c709aa07641ef404b822e059442c8279083e) (q (ReplayFast.packedGroup 6 0x9cc03e877701d62bea099c85102be008c0128af308aa2bd430d8aed0213127c38540fd850a321c57a809395f2164407987cf0f2e211c0498afa81e71f3c57a80f30df6104c11340f381e62b3c57c40f380a6367c438869503b603cc01d82b50d4d03ce6ae8af51b3e21c457c8d0f15e21f3c5768c850f2e0a1437d81310d2a359c2d981e50c3632743a98759196632c408087af051218cc3e38d2104e6016c11287b3012e0c8407240f1959e2be2029c05315e9020e2b989730c1d014e0298285190e036464e87cf01062bdc57c85910f2e03c413b822f0f722bcc02d81430fe103c657d8053050a321c0418af90f2e036464e85910362024e57c87cf04ee20a43dc86010bfa089c346888b04e6225432c408380a60a1464380d9193a1f3c0418af90b22211a047c1090195020e0298285190e1e5c57c40678f2e157454a808e80a721946878af10df604c457c85b300a6348414483a3010632743ac806701262b3c57c849f1a6a34dc0eb81d11596080415a88df0e32118c1928b0c80cf1bec3088af9026216cc68780531a420a241d18af5010632743ac817304822bc42288273001a2194027cd351a6e075c0e88acf058e03c43d980010f2e013c0798067025d03ce56780950402045c38c876d064a237a078c49f012a1c2a041c6fb15f204c42d98d0f00a6348414483a315e22bd42288273036221943e7878501061ddc07887770f9e09ec0758afa81e3184413a80eb15f5020e57c8af508a209cc006807d0c22127c15a8aff03da13040b3808281d71b6c075897315fd03ae3d9853d0a261dfc36f8703088e15140f98567055e09a2041c0eb15f501f63e78001057e2bfc24f807d0c362bb203ec48f012a0c8457d80eb00fa020c3978aed0e1503ae3d98513070a0cb43fe8803026610b43e281df0bd6152c57682b90cbd004e44c889708f60f342e5400d801a004c30840538df6014c6cf869510e1030e11686e281671b3c57d40af84fe0a04308407b845a12ba039caff0ffa106c443406f9052145a033c5970b2a1e8a02fc8290cc5014e37d813115e21a8c1d185b315f206c44328d0f0f9e11f40a1822515ea35746cf8d6710e2079402987970c363274567806f0f9e1bec57a81310b66014c30d8d9f10e235746b381e5044a2bc40d88865012a01cc02f81a705fe02bc059819d031d017e1128d9f10e235746b381e50f9e2bd430d8067012a0fec034854500f608940a1847d01e6034c0da85d500bd01ee1c7805d0836221a039c7cf15ea186c07280eb033602cc057818e80df32142d18cb3196204043d7862d0c661f1c13987b30ef2127c2d485ab0b4e166c0398af915ea1e5c3e781010f5e32cc65886330f8e09cc3d9859b0c36367c4388d5d1ace079411281a701ca2bd408087af196632c431987c704e6079c037800502b607a2037c7cf15f22bd457f8cb302021ebc65886330f8e09cc3d987790b4e1e5c24f85e303b206b419f864708e6105442c880300de0b1a039c07301a606d42ea805e80e72bd43bc822503b21f3c07284bf00ba016c27282c700020bec20a87770c8e058a037c7cf15f22bd457f83fb084e105c319862d0f2e07b457d8829065a198c35f81f904ee07a42ca8677101d01a63e78af5044a186c04a8069034e0bd2034c2ff01ea03cc1fe83b080cf016c19080e680a7367c43886fb1aba359c0f28af5044a050c0ec81db08fa04c457886a3074616cc57c81b110ca343c5768c871072019c57687b903b2076c23e8af100d217c42f9805303ce0254112814303b2076c23e8af10eee1a4444385450402056c105886d0c1a0edc21281a7033a01bc1568219105a03c2037c3b5012a1a841fe80f301fa2c3418e80f080a7014c27282c700021f1433586cd037e01bc20d87d880df2bc43e8836b07b101a657687cf08aa02543dc8af503b209dc25b8431093e1e643c78ac900d2144c03782c705e2010457f80c30ae6220a037c1db03b21a4457d81e715da0254112847d0f9e216438c81ff08e6144c3bb8aed012a2bd4112814300aa2bfc2b989730d1e12cc1058057088e01bc0398425034e0674078823d05de2c34062807b046d07fe2728041004207fc104897315fd082628984b30ae62bfa0ffcaed012a030c17780f080d3079c112814303b211f4029842f058e0c441858afb091e20a41fd832101ae0c9436f877f0a8a0cf4105886d03fe01bc0ce823080cf09cc1048d8b042a1df40218063084e016c3488321036a0ec415880690ba9018e57f880915da018c289805315f61ddc386406395ea08540ec84e5058e2bfc4b980670ffa082c32c87c300c609243bb868d15f5019e20d885280872bd410a82131012151437084e504ba096457f87c3055a17540f489730a26010c026871100cd1b86029827b15f61ddc370436b86c20dac0c9488392e612ca11bc079046d06c6449888315ee2bd423e87df10ca2bc40d88af50f9e104a0d8caf3044e050c1128273042a06c2449c6fb0262298c2d9488395f2298c11381310b66036464e8285190e16443da877915e921b623e81f50749080e24282028d9f0ba443686ce90fb0ad40ac468995e6050c3444865866a2c02139cd751aba367c13948518f9e184457a86fb0826089a308c85111b512fe64e84bf01b21842428c4e50d291ce669588a483c72bdc6ba81e30e7109ae57787c504d6) (ReplayFast.packedGroup 6 0x63c57c8ac9158a054c17682e9087e05343944153894228d45168a250242063c57a8a9515f61fdc518813102a61b14578418f95ea1c5c57c805395ea09e457d83f507de0a045128a2d146a12845648ac515fe23a438380fd00a61ab2098caf502622bd40c7855b0aa628d45128afb094204845818a31145a054c394819d15fd063e1fa8a35144a2bec3fb86dd15da0a04250812115f22b24317804509f2257c4ac8af5152a0f8c1f78a2d031e2c0c57a8a95025613241bd81270f9e1c7a0c7c10f15e604c4296845b04c6063c58183ef032a0de41f2418f95ee1ecc33a86e70a6607f405a8a11067104c651a8a2504f228b457f88e90d5a04c2090cacb15f1043e0878acb15f1043e57a8a9515f61fdc1fa83ef050228c45128a2d146a128457c8ac9158a067c1fa8af504f22bec1f18a25145a28d432a8657012606f40dd81b70242156c1748aff11d21ab4087412195ea2bec2508a35145a289457c8ac9158a063c4b08525159e09e40c88af50caa2b145648afb07de0a0425082ed05d2032c3a287cf15ee04840e58b00832318bc0c8819b016a1a3c57f419b95f20fbc13c8aff15ea193c5818a9511d21ab41ee8aef056a207404a8077064a001447183390335067e4e08053033e2bd40a98190833f0644264405395ea0bb4029415395ea156c2a98b03152a054c57f819d95f61fdc27c862f04f20a04474868f0d5a02d40ef805f03e20b1c3e9419b90b22bda0c8c3ef05021f3c37e8af70242072c580418f95ea2bec3fb83f507de0a042fd84f9112a0bb40298af507de0a0432a81eb0ab61d140658af70f9e04840e58b0080a72bd454a843f00a62c02049cafb0326024c0c8418b95e615440b0876882c72bd429584c90f320bb20a2c8910c0e21342a0414195e6016c213868882672c0412e87e482631c1c57c412983a6073c0e281c10da21e442914113950e10aa088caf7002623e419e401f82c2007c00d8017082e04e2084c7cf0c362bd207ecaf1149a13ac26a40f9858622d422b40f395f625843ea40f18d7208ea073c521081619e2058c25109a502b65798d21097a1ce2052c56f114d025e51e87ed077d024e27b8aec80fb2bd454886e280d30c4c31a406389ca08e2029c7cf0e121bf45818af70282072a027c3db0a710136310850c80871f5c75240298abe15844268e48804b03e4577400195ea000464d80d90df604c430c85b315de343c3e780530002326c06c86fb026216cc57c86191a1e2bc40218c8700520a24690804d0bae01340008c9b01b21bec006861100221a440008c9b01b21bec308804f057e000464d80d90df604c430c8d0f15e22be42d98043190e1d4c65880ad0049013e6878af102622be42d986190086321c3a9804d009e32c422a849f0c6a0294012405395ee09cc40482130c3622e4424404f8002326c06c86fb057e1842012c0011936036437d81310b662be45788619009e10c40268d0f0086321c01482891a421d4c01283431601013e02680011936036468786fb026216cc5788af9001a18640218c8700520a24690875319622bbc04e85a10bae18441638275009e02b4058802506862c02027c49f0c6900960808af10496042c2ea8129031e062c0cf83611b3e138c0128870809b2bec0008c9b01b21bec09885b315de343c578886515f218640218c8700520a246908753009a182457f404d9052298c2898cb31962044408984770f721f3c2ce85db0b3e177c196877f112a0ba42238201071219943ae86cd06ee05140fa804d090a15144278b0107b21094114404d8cf6200c57f404395de1ee411140239aba15ba000cb0110ca2bc4029804f00022bdc57a804d00022bdc6cf88711aba2bd402780f300a621946878af10f9e104c37d813104e6359c6c48d8b1012084c228821503c607843be83a3051234840af86110046298c57a8d8b1b121df423e87cf0c36018c0218aec80472bd43e784131a1e0a24690889f15ee357457a87cf15f2104c37d8d6715fe327453181a11aea35f40f2879700fa1afc0118c8501ce106c03483fb0fb101f653181a10f9e025c07283fb00de2bea026caf3044e057c5a48143044a04c41398611035616cc1098215009a036414281e9193a321c12c87e70125008e68785a30d021ebc251400180a6343c578802315da321414286fb02622be42d987b31b3e21c40008023190a0a1437d87cf15da04c42d9861b15e9000664e87590b460a2465981010f5e34840af8af50c221e5c3bc80010e9e169c03e81ad000a07a40ad802583ce1a52011c05308aa02540118025021103ae14282888047008c64382850df604c42d98af102e6343c3a98c9d1b3e21c4027886510a2106c34a80eb12e62bfa075c51314c61f64436402395ea014c0758023004a03c424f870a81d703ac06c8c9d0f9a088a075c0530076219437d849f1b3e178c43882a30d2901f63e78646809f014c03e8025009d01f6029807d193a036437d81310b66068c6878d2105121d640b9824115f20e8c57a879715e2114413984190f9e1ecc04b849f0e15013e03e8c9d01b21bec0988d0f00a616cc0d18d2105120e8c5788af508a209cc3ac817304822be401d8865009e214203ec05315e21f3c09980530fbe01f40d18227026203f42d9407d81e62be457887df10ca343c3e78af31a42115457a84130df60a2409883a308a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bec2358af1148a1ad43cb8aff107a0eac1b7882909e608bc02e803912c217dc18882c50bca2bbc46f809501f60fec17f80811596117c24281a1099a2354431885e80730ad457d838908d62bc452286b50f2e2bfc41e8ebb06de0eac2618f3f007238f42498e8f0d7e348c005839f03a234ac16182370a0639ec29b8f6b10b2072c0fb82910aea0e1c0d1870f1c4e20820abcacb160500e601c8acb160500e643a886f15f62bc435f815704f200e422682b5014e2bec43a886f0509029e57884f30f2e291425886dd08d61b64197825110ae0b645778079014e19fa142caf1148a0a120abc87510de221457884f306de29141ae8a37159e0a6c0ab84d085371ad443a805d056a107c1bd82ab05360c121bdc22f056a11ac421841f10b218d457b802f0f6a2bbc42b869100760dea04cc09911b90f16581846b11a505fe0bf839a8307135c180417f8baa13040c1417582fe05d41cd43bf9aba15ba1dace8f15fe294443580431ca63acc40043a7874e130a004c479064a002219fc6ff067d0bbe71882ee873b19a41ce83de8763143c1ee43ab817202d420e43a78dd6010a1d1c0b9016a136a1cfcc9d0bfa326a1c7c143084e03c21c4caf10cae0c7a1c2c3370df2173a0a9c79702a6032a177c24305dd0c464b0831086f700dc11d436b9aba21ca1b0ce7b0b010886578865704410d7e32b8518829b053457d434395ea1bf43b38534867f1cc412e40c988f211d458640c595da032406280450e390ce6080812c8653072c6af856e86231e5c208411d88d62162024cb01022e2b2c5648ac516062b3c15a8afb062211ac41487b306520cd40ac88590e3611e424c811d09221d54040804915e90c4657d882906222b2c5818b01022e2b3c19487b3056a2bd4076856b0ec60abc0ac431195de1824429859f0b3a200c3d18af48337209457a40ed96062bec5318b01147a20a431182b501da2bd419487b316060ad42c7847d02b103b6037861d0cba0fec5bb83108093298c57d80130d1e017457787b3059e01bc1fd8969103a19d45768a390f2e1b742cd8251060203b4072819b009218fa194c6fd15e908fe578879501b608fa18ec7950bce13740ef4315813a0e7a08dc50702360af2188c81d15d908361068aec861b2c041d38b6b0755044e10a8873020215da05bc473022500965778513016e0092185cd9f114d0bee40582e104950bd65798453037608bc358876885e316443c98466815b082c0568d0e85df1c3c12e82e1909a3912165ce2715f620bc2418e8304ba10da164c527059210ca110caf1149a0882105c20b114a0fb43f080ea858f2bfc2b9828881e303c4579423d9aba08f457a40a38f06028c3e2423d8ab208f42568d7510e50b0e45286ed01b10afe43986ed04290ae6526868285632be457a86fd15ea2a5457c86570f2a09dc39b843e85470d7c578428995fe25cc2664287893618ea07cc96d01f10a1657d84f312ae12c2139cd7d02090796242847d03c909c627681de81b3036445283ed0fc22012135c1d1041209a664e81b5190d029611482310a0602920eac2290462140c0e581d484c70b2c57a425f83a209c212ece6108690966730881e849739841f442499cbe207a014c7a90051090e3d48e4a84831e9c014423d9b2a21c211bc25f1ad9002e12f800a840b08146b54231840a35b2114c205001508562d185388427168c6b4420b850a11b2104c2850919036606c846c83ff26ac33041f58e962bea08cc119050d043e008810e817b02f4576406380c62c0a0f6cacf15f1079e1948afa83cb132c58141e395962be204bc09715f5007e00f8af283c320ac408416b8e0205aa05bc3f9016d075e401826a814b090c6ae80a483ab229c12141d394c610ea0e8c0d90919073e1a2864083972bdc6b984ad107507165778c9d02e609c20e0caf9036b1ed411141b1856602620c8c4870321069e2388afa834b32cc3138cb083473c2c2bd87b10ce2112a0d0c081090a0f120cfcaf115f62bb406f836f0faa07aa0cec7ff15e1031657683190189066e1c1880d09c104a63d6812883231f2c1ea412795e2049c0ae82e1099e064a0c7c495061a0c020c6c1010f5e128c0d6416386262534180414d85d213d4059414195e6109c0a18141044a016c35c413185263c7c79381170871048673d85ad0b91043e5768099062903e64138516817b2bec27780bd0a0d037e57684f3023d03060ea889081272bec40d863680a72bec44d88be80572bec3fb83e307ea0fbc140827f144a28d42508af500a60874015805315ea03040298afb07c60fd41f58a31144a28d404940c195da1e5c57c402b8c5e13e436e852515da011457c8acb0f2a2c0c578818d06f6049c2e78099058e030401584568127225c0d28af5152a1fdc57c8ac90f1e037c2ad872301260ba206fcaff11d22bd40d28a9515922e7c3c7878302c60cf432a864f0a360ba42b281df0a4212ec0a48aef00ba218c43380df0ad62a8426640df95ee1a2458040938fe62702029caf5152a2bec3fb827907c60fd41f78a25145a28d42508121160605343e78af90f0e1e2c029812b0caa195c578809315fe04c447482e90ede1c1c087869b15e6037c25d8511012a212c299851d0dae0b0c07c83f711c505360a68af5152a2bec296845b15e204c457c815395922b14176414d95ea2a5457d8a310ab6) (ReplayFast.packedGroup 6 0x14243e7833508d6056438d82af0ff608cc305861d10f2294452f84fd03122b1433a405d856a2c040e7805d16a22b2c0ac405d959e2bbc57f805d016a2bb418782b510ae0f8c18b8b01082e0d140b08af711be025446e846b0e360614565846301da135c06a40b595f6124c11d8e7b1c4e2bb45678aef012a237471e81cf190e08240e28c9d058608c40e581f710421c3c11485030aaa09041c38e8f1d3a15fc57b84ad1ae605cc75d86a31e7e2b2c7b58d5d047a02e405a850b02f6348c6878001094a38c40d38483028a3a1433e8121118508f657d8acb1ed63cfc249823b1cf6389c5768acf15de025446e8e3d039e321c10481c5193a0b0c11881cb03ee208438782290a0615541208387061e3a3c74e857f15ee2bfc75d87cf1aba359c11e8eb30f920a7c15081fb1d5e3a6474188911c8a38c46cf88f6847b2bb402684c301ea19543b087410d0a12a211dc1cf04762d445808acb10f908ee54a8aff1602073c3e78af715f628f441487f7047606e4327898f0c921eec19a89c1028e0eec0b6872b00560cda11dcafb10522bfc5658acf1602073c3e78aed00ba2bbc04a823b02c20d1420b82b507a60c3c46f870b08120f8c18b839108c6121426b818501aa1afc360858f0a2d05b657b87df110a0eb4242816c84772bb40e78acf15fe2bdc5778e8f094e2bec2498c87041208a46b984ad0a8e389c0e28c9d058608c4011855503ee090404a88dd1c7a208440585791e7e2b2c7b587491d761a8c3e78d5d0476359c6be88bb1c62391444882591d3a3acc3e4829f054207ec7578e991d0a069c6cf853e847735745768aef02e632746b98af7190e21cc10a84971a1e348c1b386e4846f096c1bb42338ff61dea106c76308c1081e3e48f6b0ca507ce6438aed100a0a3c691858f117107a657887950cae28fc06d806b03d213520bdca3f02f507a6054850104a9073e0e78b0083771bf439d418595ee1bf42b58763059106066ae826082f71e543f540058dfa01743da87fb0eaa182c35d817b03d618e40dd81810aa2061400240bf990e082c57681730426367c47b4005800a02fc0f441cf866a2b2c421416d8dfa1ed41638b7d0c2e083c43c816c837f177465940d595da025418782b50606058420b839b035e035409f810f0c9506f613c820683731d241d8410d95da0f2408683c0836f2c0423e8b01065621f20d9c05d0fbe1b0407841a18c7a02ca0c1c2c1103105ee02e81470d7606ba0bcc8cb047901a64ab806882eb1f3c384884282af023410641058cea1262072c36b0a7d01ae35b84d8807b09e424e8232805b1e1c08b802c807310a44d886dc806313ec1f382a8805b00e43518afb09263a3c35f8d2300160e7c0e88d2b058608dc281822f0f2e01745658b031ed60ad4018816102ea2c0420b86f905ee0d141cd8a3d01e200f457b8d73039606ec0df84ad0f6a14341af8aef1a1e002440288771afa041414881ed1d76389c120817904f209fc2e78e3d098220840ab8d5d0d32202c057802d10e615e47188d9f05fe039429f8e450ed601ac0d3825910263a1474e845f0cfa3a641c987c91d5e3c7c797829f03f6161c09882990b2639ec033832282f3105c5818009037a06e41a282b5039e215c20083090192204c22f4175807200c40b08acb16060ad435f822f00ba0dd442d833b07fe0e4457b87b515de2c0420b83850736118c23c80f1005e00b4392839301ca0cc426b817b08dd00c65658b030d6a00c20b3c08102cd02963cb82ed02a610fc2ab865505d100c657d8031147a20a456581a115962c0c15a846b10b22bdc3d58d9f073e1afc69181d11a560b0c11b8afb00622c041df88a702b2210c0528acf1d762b145648f3f1ed600e42498e8f15fe08bc3cb805d0fbe294444280f1008638f41c985750366221471e8829147a21ac06f87ab15fe2944021846b1d762c042498e8f0d7e08bc02e818302ea05e41c5418380021bfc4058579030506ce17981bf06be000437f880b0af2060a0d0c43b118e26c44d68b03056a11ac42c8af70f2e1b8c0fa84c88307221471e886b147a20a47478e270dba38c43fb8e451cf6097474e83b482af2c0c15a837908ae11d42348725030500c65658b030d6a2b2c581846b15f620a479f82b51ed600e42498e8f15fe1afc691800b073e074469582c3046e140c117879700ba210c22f885915ee072c3da81f705222c04407803107320e3421383831c7a09342ba8e271042202c5678ebb03422bbc0ae84c102ad06860d981b7037606fc2ea850d03e6068c38782491cf622444b08e451c6200042798a450d5e19441e54031960611ac15a845f160211e4231880f15de210c79f80f1006e0e4c1c1824d1c4e13041208acf1d76055c17985d50e4a00c426b84050dee11ba0abcb0106b23c7c5778f0b1ed62c0c0af847f0c2200b471880e504860bec1908e3d1c8a224412c81a3094e0d8204fc0df0705020657783210d22027c04040df84a21b7201cc0390a6e2c0a053c95d112e12c2040c02d01c900e615a803915f62bc435f805d063e0e24095833b15961bcc1c88af70f6a2bbc5678789014e21140408856814f2bec01c8389056a2b2c3798af707222b3c3da8aef06761e5c578831f02560dbc41486bf00ba0204053885705d21b6418780de810308bc1f583f507c608ec1988393160100e60ab8789056a)) (q (ReplayFast.packedGroup 6 0xaa01acafb15ee2bbc2b989730c2e083c18d802b8cda18ba004caef15ee14c42ce809d12e615cc1b287b50dfa185c107831b111e19b4312880310d21d040f880750c95001606a8b010942012c002802b066d00165628ac9145a2b2c57d8b010942012c0b08829147a105c0048345012a2b3c57b8aff056a0c3c0ab87dd0e3210241f1800500c202142398b95016e117c23a81c7032600d4325837d0e09021657d86fd15fe02940d0868f0b7200b43bc40059cf6012c2508acf012a367c57b826b15962c046ae82050396229c0dc8afb092638f471384ad1ae608a42a383510aea0e1c7478e9d0afe2bfc15a830f08121c6446f81571ed62b145648a2d02c220a4351841700120d1478f8ebb0dfa321c002868f110e226444d889d112e151408688e1009a3acc3e485430b0e021457b8447112e226437e87950cae032c21f8079151a08b43a080d1161e044407d80d3028e04a40d740859a1e082c6b382211c6217647418e99018e2c0411787b308a6348c22c850d01d63abc43981fb0a7e021409840c7820a051c0e6848508ea182c0c582cf00dd01863cb869915f61bf41af806109e62a3405383d100be1bac3748b0e80c315b42e381a080972c0457d8417159e128457b86fd15fe2bc43ca8657149a0e2451a8a2d15922b14518864301ca036c3478899112e2254223804b152a059415c404b808a0e2457886570f2a025415a830f11be1f741fa843f019611cc546807905ba0b6402580c700c2009a035caf70f6a2bc432b87950dfa2bfc061806b043a185a035cafb15e2293432b879515fe08ec1d1806b09e6197211dc0db0635052e046814a81872bdc06187fa820b2bdc37e81048303321c71e8180846f255c05942219b3e23da10ec22d0245067657b8aa10fc5053e110819d01b6053c0f7c0e5063507a6580834b026607720f1ce7b1ed63a0c74f867d0afe1f244608af70f6a2bfc2b986fd160605647478485055e3a643fd876703c63aba041c5090c26020a0f1c15b0e79073e57b8d73095a09ca0c1c183160505e643b82db114e07246ae81788393124c71e882110163c7c1ac8f0b1ed638c42ec801b06c2129c74781a2823b2c0c15a811c820304043d787348343066c0d041bf95da166428a41b99c4e2bec71e84930f8106c629f818995de05cc64e8497057d061671885d882af100418b40b98d4a1bd405c408b95da16440458156803b0a3c15f401b84920b8412c4015803a006c00a8aed012a19120b6ccb30c6632c20b4ce3d15f6124c13041459c7a1bfc07440c19c663914060405d95ee35cc256805c825f01ac06a40ed96020ae41dd833302d103a638787bd05dd039603580d595962c0a05fc0e51c6502e63f4812c816b21dc6cf88f68153389c16b848304b1026622280e905b102160d3883e80d7021404c800515e201ac3ca8aed159e06ec46e409995ee078c42d408580d6001457881cf15da02140ec8acf147e21d44428a37069a04cc04c408580d62bb40028af10f2a2bdc56781bb11b901ae0e7806b16a22b2c580887c80d700145788a3f0f2a195c06d81cf0f9e2bdc57f808500d62df43da8afb10520ad40f18a2d046612141c8406b810a2bfc5768af7000a2bc43ca8acf03763aec64382091a1a082c11881cb0452140c0e781f7052212b46b98e3d0fb602a432b8a3f00d6136406d87cf15de32740f4825702e602fc249828d0dfe00a474785a5101602e45788795037628fc32b87cf152a02d4210827105722c043dd833b077608fc20b814702fa033c1d68319089200ac17e40b99cf61c3c7138e9d1c6235742bf8e45042a367c78f88910a7e3a0c0d3867d0242164c3e481fb053e0a4c793858d01721c2c1fa83eb1d7607bc565864b1ed600dc21c87690532072402640b988ba14dc13b8f6b158a2b243d58439074e0a6205ac7cf06cd021657f8af7000a2bc43ca8acf190e0824686820b0462072c0e781f71c7a195c51f87db0152136406d87cf1e7e2b2c7b5808515f620a42498ac515923a3c07680d50842110405a87cf0be2211a05acc9b025e2bdc6cf8847037e02e2042c00515e228fc5658f6b1e7e2bfc5768af70f2a2b3c64382091a1a082c11881cb039e07dc71e87db0152195c03580db0f9e2bbc64e81e904ae05cc41484930a3e0a3474783950b4a02d45628ac9028a2bdc0028af10f2a073c6438d0d0416082411881cb03ee28fc32b84d900d6036c3e780850ae205b457b87ab0ebe1ba411b416d874e367c05c4145884211742208af71b3e09dc05c87ab008504be26186e9008503b6580882915ee2bc43ed80a90cae2a5424481b9066a108433b87bb0c920ae40a383bb02d903563ca87cf0b3a211a05ccc870412082c11881cb0452140c14885751cf60e1c1098ebb15ee12b46b988f70dfe1c3c74e857f111a321c719853f1aba085205acaf10f9e0d9c5808af10cae2a5419a87db01521e543e784210cee117413882b90fbe21e443f87bb0776051c1d68485099a1d1c097405d8a76367c29f402f8462008c0fb4005839e00145a88b01159621f2002caed15ee02e40dd8795043a073c3e78acb160217bc017805d0f6a2bec4148a3d0a120ad457f820108d6056423180b50e3611e421382b303621fec305847f006a197400288c88173073c5678aff00ba2bb446e82b516022b2c05acaf70ae61ed457d882916fa) (q (ReplayFast.packedGroup 6 0x3a3c02e8aff000a00fc5178a29131639ec79f8c8701ca125c185868f10ee0a4444e889b11c201346cf80c280c72c041a48132807f00fc02ec0d5056a0c3c39680630c6a010c57b403f81aa127c01f8afa80af2bbc2b987b5056e108c429851303ad012e687822701b2082c3d980ed193900fe01f80d515962c0423e887c807f017402580050852298c52f8a510fbe2bdc021803e80432c040a1847d044a01c442b80f100ae0084272834b159608e202ac80504d203aa021c0db15fd00fe57f800501aa11ac15a8b0115ee2b2c21580011cf6343c3ad82270462072c0fb81450452140c1488029070e3a3c74e857f1ed61bf475d806b1e7e197c7138e310bb23a0c33e8e990f920a7c15081fb1d5e010c0778e8f08d6343c3ad8229044e08c428182b51cf62c0479f8f6b085600040fb8e27052200a40a28e31070e3a742ec857f1d0619f474c87c9053e0a840fd8eaf1d4a3a9c17582e7016e0224001873d07fa04e40ad803f061a057c02a825304ce0a0a077c1e315dd03b61118c8680871e3c3cc8042816f3a9c75286e3079d017606a8b01150e017423e887c80bb012c00284290fbe294452f8a631a46035415a8b01016e000473d82271a1e1d6c11881cb03ee05141148503052200a41c380d5056a2c0405b8001150e3dac5488d0f1d760cd443e89bd08c63a3c74e857f15fe001406a8b0108f201ac1008af70f9e20a451e8e7b0d463cfc7138e310bb23a0c33e8e990f920a7c15081fb02423abc0d38ea51d4e0bac02182e505ce17543af87ab08060ecc157843d0ae622745778c9d0dba05cc643805c81b7025404e81bb0a621e5c097404b95f62b2c06a8b01009611f443e40d195de15cc1b240239c4e38f469588a5046200bc0118291037220841208e9d101621ea025c30f15fe001406a82b50f2a2bdc37e873b06020fec21d87df105211040e98ac9158a28fc32b8b0108d60cd438d804b105228fc4de82df151a2bdc57f80d508d60ad458083350e360c3c3ca86fd0e760c041fd882901b626f4546800515962c047478aff01aa0ad419a846315ee11ac38d887d00d608043ca86fd0e760c3c1808d731a46002c25685471052124c51f8e3d1d7639ec79f84d71c4e03442798c871aba082410281cb0aaa07dc2ba81b9070e3a742bf80ed01c6080c07081aa81db1a8c6918c9d03a234ac452817315ee12b46b98f6b1cf613cc6438d5d03121d5c6b388cb117638c42ec8e830cfa3a643e4829f054207ec75784c3009a1d84343817705e9036e57787b50ae61fec30584f103dd012e2f682d904a2270416f80db09e60394371804a81b70b7c57b86570d5e1344068815110c20ba40cc86c281a3195c35784d1067a0554374860b0cb9026e0ae813f0ed101ae06a849f01aa01ac0688af700c70ad45658acf11ba2c0404d85ef0266018a068c0d500d62bc43ca86fd0e762b3c46e406b80d6035439681b6818f0fec4b688de80d72bdc37e8af1147e1e5432b80db15fe1cb45628ac9018e2a543a4806b091225cc2b980d10aba139c1d7873304fa108407684de81a32bfc4b9848915e21e5451f865701b62a540a580e501a6102c068406b818e2bdc5808aef00d503b639f86c881a725cc4c7864903d61fd43fe89c102fa01d45db888881a31bf424585350ffa0a1c447406b959e1cb457887950dfa28fc32b80db01aa01ac46f848507f62bc41e1845b11b219a2063cacf15922b143968af10f2a2bdc37e873b160228fc32b80db15fe035418782b5102a0c041fd806b090a031c2b987b5055e18ec14387fd0f3e13f44968772818f2b3c396830f15e21e5457b86fd0e762bfc06a82b506020fec40a8ac9158a28fc32b80db0fb6031c2da85c50d32032c255877903d60a1c01682f8818f2bfc06a8b0115ee01ac2428acf0e5a0c3c57887950dfa1cec15a830107f628fc151865701b603940638d23059e298c3d986b300e6205a063cd0d0eb6327406c8231039635cc1148af7095a151c3968aff000a2bbc643830b052205cc1098e8f159e2bc43ca8e7b147e195c06d82a3158a2b240608acb1e7e367c061cebb15ee12b46b98f6b11ee00a40a28099070e3a742bd88ac8183130c37483a6813338f404c40a595f6389c0c24099818235740d8406b8e5a0354565887c800b001424e80d480c31a343314005800a0cec06a400580c22c0419b8061000a03541408b01082e11f41e38195027a0da4227406195f60184577800501322bfc2448af10f2a195c07e806b1602105c57f8489152a2bc43ca865701fa1b2c1dd8421057101ae58185cd00d5026657880051602105c06a811d16020c3c15a847d078e174c1b68098810b2bbc2ad85690e6604941b2407592e6223a035cb0115fe22d432b8a9503ca03b2030cb0101aa01840028acb056a0d143b88095046a03bc0ca8acf0549018606a8af10cae1e541bf8005061e2bfc15a8345037a1934091843f08122bec4148a4d029d012e091831a800b2bdc2508acf000a012c57780d5061e1ed413c8aff056a1c2c182809d036a039410b404b84f2128404a8321043d001657d8829000a2bdc57787b515fe15cc4b986fd00961e5c2c885490bf216ec2df85c3029a1d84065404b9596001457f8af709420394298878315de25cc5808afb061e1ed456786fd16060d1415a80c300d600241168119063628b4346402b81fe) (ReplayFast.packedGroup 6 0x321c10482290a8e006440786a310fa11e415a846b08562b24562830f1cf63aec57f8aef193a071404a88570e32237c41488a511ba008410d83fb04620efc0178d0f1c4e0e0c2aa81b904822914128824d070e0b7c0068f3f145a1bbc20b8281000e00fa006c24d16023a3c7b581c9034600343088ea5009a010404840198e5a2b2c5808335023a2bdc00c81b515f62b2c00282b51a1a1d6c64e80d904622c041df872d066a047457b84ad1ae608a42a3846b005e0a44577801902ea2bc43ca873b11ba38f418787511d1e21f47b58ac9158a39ec75d8aff148a0c7c24984f306de04ac2ba841d014e06e41c3802b03463cfc1f983e1082e0e04198825101be0e4c26981f5088e226417480bb0b860d4c27f402b9d4a3a9c261893907a1006657d80050e5a2c0419a8acb056a047457b817515e21e5439d8e2700562bbc3da887d15fe15cc15784850ff6326c643830f06020fec46e8d0d158a367c42380191966069430f85dd00e500ae57d8acb056a3434580872d066a047457b817515e21e5439d88dd10fa121457f802b0ff61ed4305830f06020fec3a8820f04ee2bc42f38a450f2a16742f880750636010e40187148057321c64e8afb004300140b988dd1c4e367c00cce7b0eb6082c1188b01077e0cd408e8af7095a35cc1148547005e0a4471e84930aea0e1c1098e8f06b23c7c7b58ebb1e1623dc37f80e91d3a15fc3d885871c6217647418d5d0cfa00743e4853f0eea217479381211e6e07ec1ad8f1100fd002e12f88a4800b035424f800501aa06da002c0d5093e00143cb8af70dfa1cec06a800b15f61ddc419870a80172bdc57d800500162bfc4b08a3d00ce13143a4819b09f60ba40ef84e90e25001606a849f159603545808005003201ac2eb806309ca11f40c1401995ee035424f8043159e001406a872d11b9001606a872d1596001457b8b0108fa2c0443e40058e5a03940058aff0e92010c00c84890f6a15cc4b98005056e039c3e28045086212cc2e0400595fe00644b9800b09121bf439680e5000a1d2454a8b0101aa00ac0a18afb1052011c1878005159e2bfc06a872d15f600ac00580190912010c37e80e500d60ad401087df087619dc2cf8064808f0844055859f0f06193c324808500e100ae00c800b15fe25cc2b987b509121cb402180e5000a1d2454a806b102a2bec51e802b061e1cb456780d5056a0c0440a89730ae61ed424486fd15922b143a48a9501ae0384071874100f20b54051831d0bc201b4307806501e210a40a38a51041a0674023402b842202ac06887830c9e00ac02e40738ee601ca038c421152a28f43fb88290cee0cd417489c10fbe0eec1d4405d8296034a023c24506350066577872d00861bf4072800500162a5457f88150032011c3c184b50dc61c3457d404781aa1bf403281d315f500663968acb1602035400c847d10f90066643820900d61a8c0e288a50462348c24b887705b608a428180471b3e229c14887830e5a010c0028acf15de3a3c57f80d511be0c9415a8719102a0c3c0b98c9d0dfa12b475d8acb1ed638f400584a7152a2c0479f8d7311ee026401486ff017e006c17d857b1d3a3acc3e4829f054207ec7578e991d0a00645778173193a1bf4256878101ea060430a8262803301743c0801903021f7c2078201066a21f42318d0f118e032407b8a3f0bda0864062405d895a321c351807702b60d0c6ae86571a1e05a2023c72d008600145678aef15fe035415a830f0dfa0394005806b00ca011c57d80210fbe10ea023c005008e1f7c2148afa808f348c0238d9f0031011e6918c87041201ac35181c5114a08c424b887705b608a428181cf052235cc3968043000a2b3c5778e8f15fe0354063830f02e632742568ebb15963dac0058e3d094e3cfc6cf88f70052026437f80bf00360bec2bd8e9d1d661f2414f82a103f63abc74c8e85008e1e0407a81810e821a1402e8d0e808f367c15a84ad190e2c04351807708d60cd40ad871b008e15146ae84cd02d20ac4687406582d61cb40638815061e2a542108a2902921a3c039804501ba08ac0f5878d096a03ec47f40199c7a321c104806b0d4607144528231092e21dc16d82290a06073c14887810aea2bbc00a80191ae61cb40218005159e3a3c57f80d511be0c9415a830f02e6327437e84ad1d762b2c7b5800b094e2a545808f3f11ee026437f80bf0036202c2bd8e9d1d661f2414f82a1040211ac19a83fd049e118c0fd84d71d5e3a6474281811a1e195c2f6874105c603dc032869280bb01e43f7403f802a0c3c2ea82ad0136043c0ee400b959e00fc1a6898b00161cb408e400b95ee002c06a849f0085015e3518e3306d614fa005c03f13160d343968071061e2bfc06a82b50e5a0c041fd803f145e28a402e8ac9158a002c69180570e322bec57f83fb00ae0c9401f898b069a035415a811d000d002e57d872d007e262c1a6811d15fe002c3da805d061e035415a872d06020fec01f8a2f14521a3437e898b160208cc242887c80e3047457b40078f661bf45808aff059e145c3b1856b0c1612641578aa10e36051c35d846908ca0cb43478545067a0f641d280070ccd002e396803f13160d3408e805d007e28bc514800b131a263c3a786fd15fe1de401685e90d1e10842a78152801732740e8806b0d4634ac45282310396002c281872d15de)))) (q (q (ReplayFast.packedGroup 6 0x56348866f01562bec51e8af715de020c3da857312e600544238aab1542131c3d085bd069e0e5a055c071049a1532041cafb105228f457b8aef01061ed42b98973108e1fec1a780b2813302ac5818acb15f102265658b02809b39ec6428aed0da602247528ea705d601340d382e7025a064203fcafb15da1e94279807f01e6026c04c40a782de029a030c08b00c102ae57c8acb093e1ad4421407595f62bb457884f30f2e258444082d300e9029e08f85f503d5028e57b856b0ec60af204fc32700a901d657d8af109e6061c522807503bd015657d8af109e61f5402a409b95ee2bb42ab87630235026636a81ea81231f540d640898b5a1d32023c265008d01167478044810b101c05940838b221ed4183407f95f613cc318407795da2bc43ce81be80eb2bec41881e6805302a4029400995da2bec18f8af100121a7424f82b50a5e00a408a819e80e72b2c57c40718642130410f4013898a1ecc57d896103c21d24067879b0e5e2b14564866b002501ae439872100d501b653181e10ced01ae6428aed10e61a2c10a8113011a06b2026c7af02da0132009c0130931019610480ac80c325cc030406395e21e9400440498ce614fc3e482d70742012202fcb0103922bfa02ec05d041500d64398339057d00ae01a802a807f38f4052803e80a33cdc74c80350da609b47888050807f3c7c5808e8f067e19cc3e4829f1d063a6436988a106b200fa02aca450cb500fe2c3803e80933c2c024405180a20152001cacf000501763768738805700ac13640579e6e3c4401a805104da0156221802a80933c4402440538af219cc3d88206807f00fc79b826d06e200aa024cf0b00921b1c1b8802b04da0d5c2c5804b06b23c72025c7750b1101263ba8f28808f3a7c75a40459d3a15f2021c2290a8d01061148502807f3dac24040359ed612e2015cf6b06e500a6189872d12960c02012c02515e5009e02a8af8804721f45814021871e2bca00ac2f115f1000e0018acb160500262068af0800f1d8417a4003893e2c0419a800315960472002ca631045000e24f8e27000a2c0400a800715ee1bf40048003012a027439d8d9f036a09ac3ca804b046207540e588a704822b2c7b5887d0f2a343c64d8e8f1c4e2bec58086a315fe2bdc2b987b50dfa12b46b984a71d76121415780210ece00f40ad8d5d1e7e07cc6b3887311ee14fc71882d70906090c125801b0345008657b85730f6a1bf44b98829051214c443c802080072374580802915f620a457f800712e62c0400a8af70ae61ed437e8009090a080c15787fb099a1b2401087650ece151431d87df14be294443c815b061a008c1db8027000500a6565887c804f2bec414897315ee15cc01a8605077900565808af115f6291400385e715fe25cc0048af715961e5424f85730f6a1bf4244801510f9008e3da85910105005624282af099a1b24021863a800f2bec24f8acb000e2c0419a811c800f367c64e81d115961cb415a800508d62c042158af7158a2b24577809511ba0c3c3a8871911be0fec1928335000e348c69582c3005e21f423184931c7a1c2c37e80091d762bfc0ea85750046080440784d7002a2bbc396800515962c043518c9d03a2348c69582c304622bfc38d832507f6025438c830f0ea205cc75d8a451c4e00a4643821b0eae0e0c0bc82d51e7e0fcc3a08417004d00560008e2703923cfc1f983e1144a105c377801503261da43cb812b07261a5c04f402395e229143ca872d08d62bdc15a8b01066a1c6c5658aef11be0fec04a88dd061e1d4437e8c9d03a205cc686801901b2348c017880500463cfc5168053078619a402f88d70d5500a63ca84f30aba070c31788d511d6226c1ce400795ee298c00340239c4e38f424981d101b207542ba823116022bdc75d817903921a9437a88f70cd2084c46a81c3190d00863468232802b0ffc1878015055a049c08785ce803b0a4412081c880332bc43ca8829048e1ecc3118a630c16017a004cafb0e5a2b2c5808335023a2bdc00481b50e5a0c3c15a800515962c0419a811d15ee05d400487970e760c041fd88dd0ea21c2c43e846b0856006471382010d4612b46b9847908c62b245628ebb15fe2bbc64e871909ae07441148547003a2bdc5648ac515fe012435e8006803b348c69588a504620efc01785550482007479f83e1144a105c140827f0316026c0ee83930e0a0cc412880df0256111c29485c50b8e134a00ecd2b114a00bc2498e2716023a3c1ac83351e3e3dac2358e7b1e16008c0e48001148a13cc00680890ca20304357400d89861cf416f83b90b6d0026002872d16022b2c43e82b508d610ac00c8e27101e0cd408e8af7095a35cc24281751ed639ec75d8aff190e08241148547001a1ed42b987fb055e1d9c0ad810b0e7a002401e88dd1e7e02546cf81bb1aba326c1a887951a1e012c000828f003a00bc01480570a7e0e1c12182ca80131cb40028acb16020cd408e887d090a2bfc0ba800d0ff6006457b87b50ae60abc3b3815b0e7a203c085860b040612b46b98c87041208a42a38e270d463a3c1ac8f1f1ed60c3c73d8ebb1e1620a40018c9b04be229411883bf005e15540dc82411d3a0e1c43d8f3f145a2154004400395fe25cc57b87b50c161fec187809511be038c03b8003046606cc18d400d8e5a00145658b01066a047457b84ad1ae6) (ReplayFast.packedGroup 6 0x1de2003c00f1e16348c64280071a1a160c5808e8f15ee2bb40048af915f62bfc1ac8f1f0926389c57a84ad041235cc0218af300ba08c41948555005e090471e8821101601dc03a8ebb1cf606e402287b10b0e35746b38d9f038223dc5778c9d014a3a0c0238e990f92013400a400f800e2bb457c8afb07122bd2003caf700422c041a28aed00122be457d82b515fe11ac38d8af3082e160c2498e2715ea12b464282091ae6010c691805d04620ca42aa8099005e090471e882110161f3c19b8161015e357471880a50036367c0e0804515de327400f800f1e1604043ab82bf0a7e069c74280470516001c7478e99045e114c286829d002e2b3c75d4007820e3aec3e480170e7a001c286400f95da2bec57c8aff004202641a2800910522bdc15a846b0e362bd43cb87cf147a0044007802704ee002c3718135137a16bc2d88354804f1e5c0088afb0f561edc01685ff004e0ba405986dd0d1e25944ae89bf137a1dcc21f400b8b222bbc57d82b50f2e1f3c17480b300161b7436c85b104a21fb43a781f10c9e173c15386a8804f1e5c57d87610dc601f432480cb151a153c19e88368017002c042402181122be200bcb011e3e0d642c388411d1e014200ac84100ad00462ab874280172bec41382368013002457a800b00ea2be2005c00b093e2c040058099002a07640ed8aed0d222bd400b87cf0c362bbc0f68010802f002c04c801503b2076c5768af915ea1e5c3e78af30282109c0a18aef0b2209dc11780f100b207a200acf1f1b3e389c6b98c8504122bd457b84ad00860d44005809915da2bec57c8aff002e357410281cb114e0904004800f1e16005413c8b0106b20cd479f8777159e3aec0e08aef0f2e1f3c3d9859b059e0c8464e8acb094e15744b0846b056a008c0c786350e363a3c23c82cd00fe0e0c3df8d0f0002040c10a8e310a7e090c17d8028802f2bb457c8af50f2e005457b81a90cdd00565808aed15f2005c2cc800915fe002c04c8afb004209d413d800f1e16129c642820915ea2bdc2568af31a46017401786111c4e38c41218d9f1ae6010c1a8824105f61ddc4b080150d463574439853f015200f479f8acb06b23aec78f8e8f00a500865768af90cde005e57a8aed15ee07045778af300b62be43cb80990f9e09dc1178017010200ec1378b00802f2bb404c8af515f2002c57b87970f9e09dc567822f03822bbc5808af300b6109c0788037002302ac038400f95f62bd44408aed0f2e15744b080990f9e1fdc05e8a950061002e45e8af88013002408b8af88013026457c8009001601dc00882b5002e2bbc039802103b607641e28691001e01c2010c09915f2002c0088009056a2bb457a8afb15e213cc3cb87cf15ee1ecc18a806910520154393807b0135005e04c810915d9004657c8acb1605002e04c80110042002c0ed81d903da161405082b50a0a0f12005c02100222be4041800915da2bd43cb8f3f1cf602643e78e2715f632141048af71ae612b43d98acf00863aec2cd8321056a367c2f1861b0352087c297806906a22b145648c9d0b2a165c13d82751aba08140e588a704820e1c57f82cf004e3c2c2358b01066a005c74785790f6200ac57a82cf190a08246ae82050396229c71386a300160bbc2358f0b15ea0b3c6b98c8504122bdc25680431c4e0d4410281cb114e09041c38aed159e3aec79f8359066a005c74780531e3d00ae6908065002a18440358e3105de0122005c099190a2bb400086110faa06b4005402795f628f43d187ed012e1b742d7808e80432be45658b0280232be40048aed15ea1e5c04c87cf052e2bba004c099016e00245a8853700462c02004caed00222bec57a8af915e2018c52284f306de061c57f80b7056a1e5c04c87cf15ee00845778321001202742ca81631052024c08a87d5032e07ac2ab8ac515921e24283860b0c5218ac1b1400995da2bd457c8011013202dc57b802115de0c843cb87cf04ee08bc0048b010566130401d87f880432bd40e08aec802302dc0f68af90132008400881db03b216140508acb068100465808e7b190a08245798d2300ba08c40208e271b3e0d4404c80b7065207dc120838715ea2bb40418af7038232742568d7315f62be40108321056a07b475d8f3f00223c2c40783590566009c3bc809d0cde058c414827b0c22357400a8e3105de00d4022853f0f620b5c74180470f92012c2f1802b1e6e210478f402785662bcc02d82b5045e02c401d81668023026405b8aed15f22bd457f8af703da00840e08011045e1de40cd8321056a1e5c3e7859b02c6029c3248761082a032c2d78096802b2bd457681c1193a02643e78c85004e1d5c0488d0f1966169c168401195e6109c02d87cf01e200dc040807100220052010caed15f22bd405b879701321f3c57781c10b222bdc13b822f16022bcc01080590566139205bcaf915962c0a058caf315de016c117826f101e05fa00bc2eb15f61cf4261801709de0f5c1fe83f101620e0a056c1370d5d02466428aed01d61d5c0488d0e814f2bec51e86f08107020c24e8083015a2bb457c844d15f62bc42798af50f2e01dc1b78537148a216c51a82b504f22bdc05381c1119d02b65768af90106127422680ad007a2bca056caed15ea2be43cb80990f9e09dc24e85050f66216c57b40ab85761742041c08915f100ae1b881170055)) (q (ReplayFast.packedGroup 5 0x1b72000c46b159e3aec3cb87b30f9e0d1c2cd8a6315963cfc2568c85041235cc0218e2716020cd438d80a30a2e07ac19387d51a1e00041058231065200bc00e400b95ea2bec57c8aed0012008415a80071e7e20a45798c850412348c02e8af7095a00bc7138d73008608c419485550482002c578838900ea0dbc5228d0d01d601dc75d800d001e022c64e808d035a021c066805e801f11ac57d84f31c4e0ba406f84b10db200cc05c80b500bd00365658af88017389c57a8af7095a32141048d7300862bcc691805d04620ca42aa8099004200bc120800915f6001c79f8aff15f22bb4235800b0022004c3da8aef193a00340fc800f159e2be2007cebb15e61a8c57b84ad041235cc0218d2300ba08c41948555005e0904580805f02021d5c05a400d801600445768af515e62be404c800915fe00840038f3f190a082457b84ad1a4601740178e271ae6010c11883290aaa090400987b5193a005475d8f0b08d61a8c57d84931c7a2084405882916023c7c02f8359066a000405a8e8f148a02440068961001d00565678af880272bec15a8af70f2e1f3c7138acf1d76017c00980010ec213cc5228651015a1262009cf0b08d62bec2498e271c7a2084405882915ee1f3c5808f1f00be0d6419a80010e363a3c522860b001a0c8c007401195962be2005c02115e62bec00484931c4e2bd457b84ad190a08246b980431a46017411883290aaa026401782411c7a2084405800710522bb457c8aff056a1f3c51e8acb16020564242800b00ce39ec0dc8045004e2bdc3248acf1d761f3c0338e7b0ec22bec5658f3f0276126409b80111d4e23f42b18414802300fc00084f302f5002e57c800715ea2bdc010846b01322bb415a819b15f628f4414879705d20c8c01c8afb147a20a43e782e901661b7436c896512ba09443b982d900f2032a003caf915da2bec0048aff004212740038af50132002c4148af70f9e127419d82b508d61c6c051879715ee0d1c3d9859b15f6027c00c400b95f620a4005400f80a639ec0dc400b804212740038a6315f600242498e2715ea2bdc2568c85041235cc0218aed01321f3c57c8aff004212740038b01068a0ad4235871b0146003c03282310652155401782411c7a208440582cf05d21ecc1a3879700c203e428b868f193a3aec28584c3002202bc6ae8e31014a367c00d804500163c2c37787b1031a013c29f81a71d0a011c3e485e3002d002e3e78af7093a2c041a282b508d61c6c051800a8023166c14a400f95f60b3c1748af70f66298c311870d0a2e2b245628a2503d61adc35d89690dba05c40fe810480172bdc3d982cf15f6127451e80130016) (q (ReplayFast.packedGroup 3 0x2437e881d11ba2bfc1fd8007066a2c02003c00f0e36180c305806e800b2bec414801308d60ad457c8001061e1ed4002800315e90016579800714c6144c5808335001a2bfc007871b0f9e25cc22a8af50c16004438180050c6a1ff404e80950015004e41a8af8800f001c5794011841e2bea006c00d0855003e42c800d95962be2005caf315de1ee401240038002000c57c4009959e2be2003ca63100d000657c8117000e2c0404c8af900022b2c5a88022800f2be45658b0280032be408b802115da026457a800915f22bfc57b8afb056a001c00582cf1052188c0008afb10521f3c03681d3147a153c0cd82e903fe) (ReplayFast.packedGroup 1 0x34f801316020cd423582b5001e2bdc001800515de004c57d800115e9000e579800315e9000657c87b314c6000404a846b056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000004000000000000000020086010000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000004000000000000000020086010000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000004000000000000000020086010000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 76, 85, 86, 91, 101, 170, 207, 230, 235, 251] 0x800084000008000000004000000000000000020086010000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
