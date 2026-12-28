import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbf57723a)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12964b276)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xf55e3258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x161ebc296)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdc5b1360)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x142e7e284)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x10de14426)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x2b7)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xce595242)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1376674cc)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1025fd3f8)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xe6dc638a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x150e9a28c)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1378be)) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(start h 3 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(prev h 15 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc6d8623e)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13165b27a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfcdf225c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1696cb29a)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12789e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14968b514)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x113e2026a)) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1cc33857) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xd5da4246)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x141852)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x108e0a264)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1816fb2a8)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xeddd4254)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x15a6ad292)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x121e3c272)) (leaf 0x1c234467891)) (.fork (leaf 0x15224444809) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 6 4 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 10 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc357f23c)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12d653278)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12e82c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1656c3298)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xdf5b724c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x146685286)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110e1a268)) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d432855) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd1d9c336)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a66d280)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x105603262)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17a6ed2a4)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe9dcc252)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1488e0)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11de34270)) (leaf 0x1a233c668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xca58d240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1346614c0)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xff5f73ec)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14f8ee)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xe45c124e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x14ce92522)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1368bc)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e43a869) (leaf 0x17e2dc4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xd95ab248)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x142854)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10ae0e41a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x188f0a2ac)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xf15db256)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15e6b5568)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643484)) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 11 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc157b2f4)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13c8c8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14c868)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdd5b3364)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x145683286)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1348b8)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x2bf)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x122894)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1386694d0)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1035ff3fc)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1776e72a2)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe7dc838e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x15369f28e)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x11be3026e)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(start h 7 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xc8589310)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13365f4bc)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xfe5f525e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x16bed029c)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xe35bf24e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14be9028a)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x114e22442)) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x124898)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13de744e6)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x109e0c416)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1857032aa)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12b826)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15d6b3294)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a844)) (leaf 0x1a233464851)) (.fork (leaf 0x1922a444809) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xc4d82302)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12f65727a)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfb5ef3dc)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x14d8ea)) (leaf 0x1f63cc5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe05b924c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x148689288)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x111e1c268)) (leaf 0x1a23346288d)) (.fork (leaf 0xf21dc33857) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x123896)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b66f280)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x106e06262)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x17def42a6)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12a824)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x157ea8290)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11fe38270)) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 5 7 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 36 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 24 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121812)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13666527e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x130830)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x150870)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xe5dc4250)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1468dc)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x117e2826c)) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xdb5af24a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x141e7c284)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10ce12422)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x18c7112ae)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12c8a8)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x14b8e6)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13b846)) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 12 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc05792f0)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a64d276)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x12d82a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1626bd296)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdcdb2362)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1438d6)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10e615428)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x2bb)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xcf597242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x137e684ce)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x102dfe3fa)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x176ee62a2)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe75c738c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1478de)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1a233c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 12 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(start h 5 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 15 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xc758730c)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x132e5e27c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12f82e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14e86c)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe2dbe24e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x149e8c516)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x11462126a)) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc33857) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd65a5348)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13d673282)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10960b414)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x15587a)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xee5d53a8)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x15b6af292)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x122e3e272)) (leaf 0x1c2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 10 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xc3d802fe)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13d84a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xfadee25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x165ec4298)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdfdb824c)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x144858)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11161b268)) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x1b23542c855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd2d9e33a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13ae6e280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x105e04406)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x153876)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xeadce252)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x156ea6290)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11ee36270)) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 5 5 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 24 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 47 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcb58f240)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x134e624c2)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xffdf83ee)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x16fed829e)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x128820)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14d693524)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x12581a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14167b284)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x10c611266)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1578fe)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf25dd256)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15eeb656a)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x126645274)) (leaf 0x1b635469893)) (.fork (leaf 0x15626c45883) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11e88c)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12c651278)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf8dea25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x164ec2298)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x12689c)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x145e84286)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110619268)) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0xde1ac2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd159b244)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1408d0)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x103e003fe)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x152874)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1298a2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1546a128e)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x138840)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021f43d83d) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x120890)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x133e604be)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xfedf63ea)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x16ced229c)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xe3dc024e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14c691520)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x115623444)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xd85a9248)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13ee76282)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10a60d418)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1568fc)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf05d9256)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x15deb4566)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x124e42274)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 14 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11f88e)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfbdf03de)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x168eca29a)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe0dba24c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1358ba)) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xd4da2246)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13be70280)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x132834)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x154878)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xecdd2254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1498e2)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1398c2)) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 52 6 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcd593242)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x136e664ca)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x101dfc260)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x172ede2a0)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe65c5388)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14fe9828c)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x118e2a26c)) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdbdb035e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14267d284)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10d613424)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x2b3)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1616bb296)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x128649276)) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xbfd782ee)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x129e4c276)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x161ebc576)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdcdb224a)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x142e7e4fa)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10e615266)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x2b9)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xced96242)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x137e6827e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe75c7250)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x14785e)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11a62d26e)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1de39c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 4 4 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 15 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xc758723e)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e84c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfcdf23e2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1696cb594)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe25bd24e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x149e8c288)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x113e2043e)) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc2b837) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xd5da4346)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1418d2)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10960b264)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x181efc2a8)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xee5d5254)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x15aeae292)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12263d272)) (leaf 0x1a233c48851)) (.fork (leaf 0x19224444809) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 6 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 10 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc357f2fc)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12e8ac)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1656c3584)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xdf5b736c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x146685508)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110e1a432)) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1d432855) (leaf 0xb215c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd259d338)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x105e04262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17aeee2a4)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xea5cd252)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1566a5290)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x11e635270)) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 5 4 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 9 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xcad8e240)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xae15429843) (leaf 0x134e6227c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x16f6d729e)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xe45c1380)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14d69328a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x116e2626c)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x14227c4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xd9dac248)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1428d4)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x133836)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15787e)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf1ddc256)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15eeb6294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x125e44274)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 14 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 11 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11e80c)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12be50278)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14c8e8)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12681c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x145683504)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10fe18268)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x63e)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd0d9a244)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x140850)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x103e00260)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1776e75cc)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x129822)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x153ea028e)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11c63126e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(finish h)⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x120810)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x133e6027c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xfedf625e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x16c6d129c)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe35bf37c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14c69128a)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee19c2b837) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd7da8248)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13e675282)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10a60d264)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15687c)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12b8a6)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15deb4294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a8c4)) (leaf 0x1a233448851)) (.fork (leaf 0x11e23445883) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 14 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11f80e)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12fe5827a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfbdf025c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1686c929a)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe05b9370)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x148e8a288)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x111e1c436)) (leaf 0x1a23346284d)) (.fork (leaf 0xf21dc33837) (leaf 0xde1ac33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xd45a1246)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13b66f4dc)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x107607262)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x17e6f52a6)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x12a8a4)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x149862)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x139842)) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x121892)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb615429843) (leaf 0x136e6627e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1308b0)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1508f0)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe65c5250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14f69728c)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11862926c)) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1ee39c5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xdbdb024a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x141e7c4f6)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10d613266)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x18ff1862e)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf3de0258)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x160eba296)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x13b8c6)) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 12 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xc0d7a2f2)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x13c848)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf75e725a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1626bd578)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xdd5b324a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x144e82286)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x134838)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x2bd)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x122814)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13866927e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1035ff260)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x176ee65ca)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe7dc8250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x152e9e28e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 12 7 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xc7d8830e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13365f27c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x12f8ae)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14e8ec)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe2dbe37a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14585a)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x114e2226a)) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x124818)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13de74282)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x109e0c264)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x184f022aa)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xeedd63aa)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14a8e4)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x12363f272)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19226444809) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 14 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0xc4581300)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13d8ca)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x165ec4586)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdfdb836e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1448d8)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11161b434)) (leaf 0x1da344668c5)) (.fork (leaf 0xf21dc39857) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x123816)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13ae6e4da)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x106605262)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1538f6)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xeb5cf252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1576a7290)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11f637270)) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 24 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xcbd9031e)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13f84e)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1005f93f0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1706d929e)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1288a0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14685c)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11762744c)) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12589a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14167b4f4)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10ce12266)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x18bf102ae)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x12c828)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x14b866)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x126e46274)) (leaf 0x1b635469853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc2d7e23c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12ce52278)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf95eb25a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x164ec2582)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdedb624c)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x145e84506)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x110619430)) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc32855) (leaf 0xf61ac2d84b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd1d9c244)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x139e6c280)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1318b2)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1528f4)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe95cb252)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x148860)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 5 3 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 13 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xc9d8c240)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13466127c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xff5f725e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14f86e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe3dc037e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14ce9228a)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13683c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0xd8daa248)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13f677282)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10ae0e264)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1887092ac)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf0dda256)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15e6b5294)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x125643274)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15623445883) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc658523e)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x130e5a27a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x168eca592)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe0dba372)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14968b288)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11361f26a)) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1dc39857) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xd55a3246)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13be704de)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1328b4)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1548f8)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xed5d3254)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x159eac292)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12163b272)) (leaf 0x1a233c64851)) (.fork (leaf 0x13224444809) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 6 3 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 52 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xcdd94242)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13766727e)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1025fd260)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1736df2a0)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe6dc6250)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15069928c)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13783e)) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdc5b124a)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14267d4f8)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10de14266)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x2b5)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xf4de2258)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1616bb574)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x128e4a276)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(start h 2 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34f603684350e6534ee396811106da32fa686c1ff1a1934e638385049a6f130c6374d3581f634c2699c1930efa063a698c285050231c2697c6d31a5b051c3964d2b8dca1be46904d298e5e174c2ea84f90a021b9c37287430a4e349e2928d1c9a4b171c3e185ca9a471bb437882549a431f1c3714d1f8cd619b46374d1d8bae17446394d1b8e620f040b7818a9a33100c2eb85b09a2f0b5c1c44d1588ee1ca2688c61f1a21344e68486131a2318846394d0f88f61ca2686c1fb18d9342e06980d518e13426399860f18c2184a683c23f047631b2682cb7b1715330e66189e69a07330c4f24d019986278a67fccc313c133f666189de992b32544814cfb992a240267ccc9511fd33de64a88fc99eb325447d4ca1994223d2679cca111e533c665088f099df32844774ced994223b2649cc9311ad33ae64988d499d3324c4694ce799262342672cc93119d338e65a88c699c3327c4384cdf993e21ba66ecc9f10d9336e64f886a99b332ac4274ca5994a20fa66bcca51079329e65388309937329c4174caf904232bc64d881299ab32bc4074cd38e4203fa668c72100dd333e39a87030aea1a6a666c07919970b240624cc98ac61ab42c14cc798ee10ac2fa8422998b27e42bb89fa9987276c63d89dc9983236425e88da997f05143964cbd8e4a327408a4cbb818a2ea40654cb984660a040f3827a992f211c4248c9188661cba649c8cb18f22332650c8e911d632763968113098a1cd264cc8d90eea236a64ac8f7190223e2651c465014e1cc2659c8b7116a222c3b7888c996f02f44504cb5996a22c44508ca9196a32b464f88b1196e21844388883196a327c65588b1196e22cc44c889b1116223443f886f1966217a654c8750eda21da65bc8a110ae1d8c42c4cb5996a32dc64f8873195a21946548855194a21146518c95193232746508c9319222e245c387d4992332443f14c9399261fc2650cca10ff5327664e88089933326440c4c95992a20a2651cca3106d32de64f8cad195632946538887111221d443b887110c2218c42b8851107e20c465b8c9b192e2044409880d100230643ff4cb7904202fc40d4cb5993e32b4655889d113e222c4468cb1110621c44318cb3909e211c3af88489963223444588750ed221da657ccaf0ffa31d43ff4caf992e200264fc86718fe21a2656ccab1952214a655ccab195a327c64d8c971046209440e8811102620344008c170ffd32b66538832995732944204ca99952329c6518834995332944214ca7905631f44164ca5907231dc41d4ca3992a327c4134c959932325440b4c99993a32644034c9d994232743fc4ca19942328c5c38b850fa5328e64887e09943324c3f74c9f992a326c40a4c95993232544024c99993a32643fb4c9d993a327c5c28b830fa1327e64887de993b324c3f64c9b992a325c4014c95993232543fa4c999932326c5c18b810f9d326e64887dc9933324c3f54c97992a1fcc64b8c9916fe2df43e54c9999221f6264bcc930fcd325664a8c9717022dfc3e64c9799221f6a64ac7e919271c943f24c918e421f5a647c0090f46002a646c0090f42002a645c0090f3e002a644c0090f3a002a643c0090f2e002a642c0090f02002a641c0050ea6001a640c0050ea2001a63fc0050e9e001a63ec0050e9a001a63dc0010e96000a63cc0010e92000a63bc0010e8e000a63ac0010e8a000a639c7270e461cfa638c7250e421cf2637c7230e4e1cea636c7210e4a1ce2635c00b0e3e0022634c71d0015319e32f800a98cb16040034c638afe001a630c57d000d317e2bd800698bb15e40034c5b8aae000a62cc5530015315e26c800698ab135c0034c5389aa001a628c4d3000d313e2688006989b133c0034c4b899a001a624c4cb000d311e2648006988b131c0034c4388aa001a620c453000d30fe2288006987b113c0034c3b889a001a61cc44b000d30de2248006986b111c0034c338842000a618c41f000530be20e8006985b106c0034c2b8832001a614c417000d309e20a8006984b104c0034c238822001a610c3f50005307e1f98002983b0fc40014c1b87de000a60cc3ed0005305e1f58002982b001c1f480049827001c1f380049823001c1f28004981f001c1f18004981b001c1f080049817001c1ef80049813000c1ee8000980f000c1ed8000980b000c1ec80009807000c1eb80009803000c1ea800097ff000c1e9800097fb0f340044bfb876600225fcc3b100112fde1be800897eb0dec0044bf385a200225f8c2cf00112fbe0fa800497db07540004beb83a600025f4c1d100012f9e0e7800097cb07340004be3839200225f0c1c700112f7e0e2800897bb070c0044bdb824a00125ecc12300092f5e090800497ab047c0024bd3823a00125e8c11b00092f3e08c8004979b03cc0004bcb81e200025e4c0ef00012f1e0768000978b021c0024bc3810a00125e0c08300092efe0408004977b01fc0024bbb80fa00125dcc06500012ede0318000976b01840004bb380be00025d8c05d00092ebe02d8004975b01640024bab80ae00125d4c05500092e9e0148000974b009c0004ba3804a00025d0c02300012e7e0028021000d2e76002801f000d2e6e002801d000d2e66002801b000d2e5e0028019000d2e56000801500052e4e000801300052e46000801100052e3e000800f00052e36000800d0005) (q (ReplayFast.packedGroup 6 0x127c250874298632c243588b0a9b0f18c43198c729bc71ed431d4df7872a079433a83049b770d6c39b4da3840e0d2a6d0c737069a1e341a34daf8e6206cc6994d7f864e1ddc1904db98c9e19543a14e0385c60d1a6f2c0cf18e6320c6854d6d85c6373a6b3c4ab095a1d0a6b0c4f309ee1d0a6a5c6071a9535962c58c6e97471cdc5d183c90e321cc26c8cb4d169e364437787329bff0dac6ff4ba58c5e18ac6394baf8a421d0a6ecc6b30d6e1d0a6dec7290926117423a4bad9a3a16ba5d0c93f12a52e8e5d18ba1175a36f46ec80cd005e1cac5d78033005a31f45d28c751aca1b346b08737068e0d2439a82e30da6359c3828d6d09821a8c62b8de49adb2e94017872b1aca358439a872d0e6e1b341a483730da635b45d08dd90e6a2e8c5d68dbd019a00b4394802f0e5600cc63e8e030cae36e26b6cba3174200b4019802f1b7a37645d680cd0e5a1cac6b687290c8635fc0d987309acf1cac39486430e5a359c24986c70d96358439b86cd068e0b8c39a83490da6125c24c8daf1b421cd4396856d1b461a9464e86b71af21d0c0d787130e61368663983671b4206bc6dd4da19af232743888da09acf1ca46b3845d08e936be24b84991b5d35965d7802f175a2e8c5d0802d0e5200cc6de8c75006237646b28df7019a1cac6f18d8718621ec46f58de118a615043974de380662e8c01687291bb2190c0178bad174236f4066872b1ad615043974c538e5a375c62986430e5636ec0d48de30e1a37f26f5c73509821c146f58dde9b0f1cb43958e031b0e314c700850d1b663782701c5390a921cc40d9818e9c031cd438284c118a6141a6ffc1f1044137f637d87011ae2161c2d74df79bee1cb26b2cba3174200b40198031005e1cac6ec8bad1b7a35940664dfb887214226fcc7350986377a6b2c7291ace1ca43218d649bef06ec0684df58e6e0ba41b58dce9be7185c3994df18e6e0ba46f7c36d1b9d3596394858708ba16bc23a84931a39357e3948d5f1aca11c26f6c45f0c0e18ea6f5cc570a15360637d8d80987f1ca461f8c3b08e137a60c687309bcb37943d885069bcf0cec3a04de58e6a1c1426085050a1610f462b8dde9bc7125c27685549bc31cb46bc87771a59377e39a87051a3e377634f87c30d45314e629872a9bb706cc0674dd98e5a00b45d18ba11b7a2eb46ec87290cba0b146d24dd9819e06cc6dd4dd78e56361c629850a9bab12cc2574dd38e6e0d143cc83489b0b1cdc1b58d849ba311f42448d0e9b9f0d1439b4dcd9672322459d4da58c863692632c77b031935866b08736986f30dc6324dcb8e6206bc6a14dc98b0e18ea6e3ca95050e2a5a6e2cb0916161af435f8c729b8731cc2b086169adf1bec3808d709aeb35d439b4dab94de2a026e0cacf190e2b426dbcb591b6d36fe0d980c89b7b1cdc6de83c90e321cc26decc7518fa2e8c5d08ba5005a00cc5d78bad005e1d843968dbd0e5636fc6d98d6d0e5a36cc22287291b8236ac39b4dc18e5a35e469687770e6a34bc64e8dc10e5e1c14213842d0a0e347c288869b0ada31ca6d5c72d1b6634b41b38d951af21ddc39a8d2f193a1ca4321872b0a7236ac61c8485090235742b68c730a6235bc6264dc18e621cb40d78d7902f2354a6d2c45d0b0e1f1c31d4db98e52190c6dc87291872117423a4d6f8d8e1b2c3668d6f0e5236ac24c84970e2636926dfcba317422ebc5d687610e5a36f422280c31af234b464e87770e6a01e438285049b7b1cb406481b31b771c543984db99a3a31cc2b685870b99322e6458b629b6f322c5b04da59b4236926cccd990e6536d635586a90e8536ce2a781b70e6136c622e84749b5f1bfc37c87429b5b1a8439a4dab8e5214e422d84749b531c14260869a9b4f17042dd85ae9b4b1cd4394853908b61c4c23a8c39092e126463987430ada1be435b86a49b0b0b541a24da19b421cd43a18d850d721a8a6d0c7351b3e1a6c35c8da09b471cd42b68d9f0d361adc6d0c6ff0e85313639584e9189a139a6cfc7350d3a1f243504d5f987a357a629cc53189e13926afcd5f18e5361e6c3872a9b3b11642114d5f9abe318c2d54d9b9b2a1cda6ccc2590f0a096a6afcc3d1abd365e6398d1d0b0a156c2d84d958e5a0dcc6964d9396120ccc5854d91969a0e545a74d8f8b6e16fc2d74d8d8b5a1f142d54d8b8c5a1d0a645cb5d19162d7a6c4c58b0c0a156c2ac4d6d9ada1ca26c3cc45188e13926c2c6f90d0635c43a186c709de1b526c1c5d50d8e16ba6c0c7010e8535ae6b587289aff1ca429c845b08e535f622f84729af715d42e64d438e6205a46a94d6d8c8635b429c8d429af305343964d778a821cba6bac6cd05ba0d1a6b9cc3f189e31ca6b8c5d30baa1d0a6b7c2e3068d35b63988729031e03242a48d6b88e61ecc2384d698aee1cd26b3c5410e5d31066208c729acb310468e8c7318c216aa6b1c3070f0a0c226b0c6cd1a821e6c1a34d5f98c231ca632cc6518e535762e287c50b85356e39485391a8535063668d409ab31cac27285af18a634726abc18f0e61344e68987329aab1cd468f8cce9aa7062c3984d518c0e117c2114d4f86461e241924d4d8aba16ca6a5c60518dd352664583b49a8f1cc40d981929a8b0b8c6674d438e52190c23184729a830b541a54cd18e5232443958b8f171a1cbc66884bd00e2334c00b81049a7f31cc68e856b0b95) (ReplayFast.packedGroup 6 0x39267238b769b9b373459b8e49165937366e68b409ca7394c59a8e491655394e6e68b3e99ab33545998e49165133566e68b3c9937326c7258acc9937370456c4cd799ae392c5654cd79b822b5a64bcc971c962b1a64bcdc115a5339e6738c97198a281264bce4f1425339e7268a2099df33bc6738cc51405339e7278a1099df393450f4cf199e233bc6628a0099df393c5074cf19c9a287267cccf919e233144ff4cf19c9e283267cce4d1435330e6618cf91cde272a67cce5113b1340e6818cf91cde272267cce5113ad34066808cf91cde271a67cce5113a933fe67f8cf91cde271267cce5113a533de67b8cf919d223846784cf7920a242a71fce3f19ee33bc67388de9c7f24144844cdb99b638fc64b8cd7193633547294f09965e39a45984de5888601ec21d8de49e0f31e408580f49c471cd42b68e229e0b31ec2c785710ab1399e37586f10dda399c1854e3198f638c26f5cc7905b603e407a4e5f8dd6397a6eacc791ba9314e35486ab18a637aa6c4cc7b1b11351616a8d449aa331dc6a84cc99906332272ece5d0e6d3c0e13c878904f53c065d88bab019d3bfe13e876104ed3bf639785010f5e13fa77dcc7f01113be618f87349def13f43974ef589f61cba779c5010e5d321664285549de313ac3954eef84aa1cca776cc7b0ab1322664486d49dd71a7439a4ee98d4a1cd2773c69f0e693b9664185829dc71a6c39a4ee18d461cd2646cc8d079d3b7e23987289dbb11c43944edb88ea1ca276ccc7f08ad3b5e30a87329dab18443994ed398f6075a768c6130e653b3e63c80f49d9b094c3994ecb84ae1cca764c2590e653b1e12e87329d8b321c1694ec384b61cca760cc7500553afe0a4872c9d7b320c0fb4ebb864e1cd275cc3250e693ade19187349d6b04ec3954eb3826a1caa758c1370e553abe09c872a9d5b0d3439b4eab868e1cda754c34b0e6d3a9e1a487369d4b31e42574ea3990a072a750c4e50e553a7627c872e9d3f06443984ca99a661cc272bcc77084532962998730991f323c1e84e85807e10243954ce999d23a1445f88b7116a329474288bf196622d445b88c10936228445288911cae21d46518876994b036c3944e859d0a32944508ca91d3e3a1474e8e57112621e466d8e3f192e335c64d8e5319aa202c3ab880c9d3f3a14394888d11223a7472b4ca9911622446548e569d3b21d404988769d372a545d28a969d3304cc3954e97840208146364e158e6a0eac39a81111c293a56051809f18d93a4e394853708623452748c72d021632fa747c1bb00960312746c2e118d93a2e64783bd07a13a2639b834d0f1e0d2a729ce53103d329665288a89b2336445a94e879b222d42742cca51155325e64b884a9c7f38fc42d4e8382ae1cb2740c72f085e39fe397851309f939f65258225149939ee4c38517131139e639b83591cd20b541a64e778e5e144425b85009ceb1cbc3a18e610a2a13f2739ca950c462a5a738cc8318e139be4e08ce3137d39b64ca89870efe2622735ca4b0bb22932734c6d306de1cd2733c1e30e6539961b68e5c9c5f34747178c729cc7052c3964e618dce1b943a14e5f8dda1bc439981e3060539761a6878b0689396e0f1838f060534e62218d389cb30dcc1a74caf87fa16b2671c1c10e5932de39881991bd132c60b8816f18d9327e14a86230e6532b616e8357060538561bb8e14995731d41fb4cb58e6e0d341a48ba71799337e39785010f7213f2670c4b509f12f365e68bed18d9324e26085110a0d32862fa85f118dd32560648761019d3266141827f0e81395672a8c99192a328467588e71926338466f8cb5195632b464f88c7116a232443a8cb1196e21dc43a88b7116a211c42480ab08da1ca265bc84f10c632dc43a88b50176215a65bc87110be21bc4428899196e22b266fccdf10fe338c659889499c3338c6598ce1113222bc65a88c8993324144874e559246248472a89111932244a72acceb11c633cc67d8ca7920a2432675cceb194e32944578e5519c2226a653c8c5194a22a445088c3116e1dc445a4ca59caa225c44a8cb11caf337443d4e5599ba337c4404cdd99ba395472b8ca5194e394c6574e57992e213272ace3f10b9394e40d8e0d103939464e68c85139d393e5038c831411393650a8593142d392e56282cd158539265928dbb164d33665b58c8d16d9391e5b98c8f16e9338666f888519c238fc656886099bf337c7238c9719b1391e71f885e992f211c3978849192e34f43944cc593f6331439a81f313f1391639786eb097613e2721c72d06da39046988109029e052a720c72d02a601146964e3f90ae01ec42c4e3d916a22dc25484a318e538ee5228a5914b6292c5268a3f0f2228da71cc72d028a2f440a34e37880a190c6c64e3598e638ce63f8c709c6307b410081d69c5f15842da4e2d8a26144468e4e1f8bb6387a715c72f09761cbc375854509fd38a621685029c4f13fc3974e25897613fa711c6bd0d49388658483351615387e2f08c729c3b1cbc37684fa9c371cbc6248c4509f5386670b85271ae1385e294852d1a3938560f8831e9c2713a43954e11892a31ca707c4790e513836029872c9c170d6416f83029c130cbc1988c709c0f025404b8c6c9c0b0bd41798c6c9b6717a42f58c729c03183c3994dfd871e0b741c44c53894a129c3a14deb8d5e1aac35486ad18e6))) (q (ReplayFast.packedGroup 6 0x262281ac9271e3540ce0a08eb2a05b0d8481650318e5e144c2178cb2a05f1cbc29d850f1df940b61c98c8ca05729e471fca89153532ce3978ef50f6e3bda6fdcd1d1c5a37ea679ccf3196638fa7f9c1991fe61cba814ce471d0a336a813ca2b147d409649c84f11275408e399806b050a3662810c93902ae24ea80fca95051e2a5a80ec72b18e23dcc01d8eb2a0372bac57e501999f6341280bc95f12cd40560d98d56a027261c29189889b0f2a546c38a96a0231cbc25b853b1c4d403e2ae8eeca01b159c6e1500b82ca059c63650098356355a803c5c70f821722802c4030d9a3f1a801c7310332355a800c72f0a223fba7ffc9e903ca27aa7b3cab71ece2ae27fec9e90ace27aa7e9c32d1fa53fee2b286769ff306740cb87409fb33cfc7af8f41155e3d0c66b8fd89fc3143c7f04fed9fda1cd27fbcc731c5e15847fac7a90b653ad62888eb49fe712ec3954ff183321cac0cf8e250e5d3fbe397819f0332389c25b872a9fdb07bc6bf4feb98a2389a7f4c1b51fcf0dd46474fe58ad618727f1c1b301893f8628a87429fbf2a3454f4fdd8e6206cc6a94d438362350a5facbf50e813f6e68e8c730ad617327eccf4715c63f545778fd796022c4264fcc9f18e13f5678e8e4b19163c7c67d8db71a093f467e887309fa70cac3a04fd1833236ba7e7c51318e53f360da87409f97259c4bd4fc989ea3a827e3c5af0f7a16c27e2c73706da373a7e1c4b71d393f06289843b0a113ea639484010b5e3ea461787ad1c1d3efe39584b70a223bf27dec5651b8716b461685b49a271ccc6898d11085e370a7ddc401092a383a7dcc73706b236827dbc7330aca1bd47004faf9f5e1cda7dac7290c9210147d9c7290862150476f4fb18e62065c0d48ca89f5f0dcc6e74fad814a06cc0654fab8dee0e543994f5d8e6610bc7ae4fa9985e30b476d4c3b9d3a30ec7134e159a4a38527d3c17702fa32fa7d2ce691d4d3e8e73483730b853ad6260850a9d671cac75987731d693e8639981e105023b1a7b0cd1d0a3a3d827cfc3fb19553e761628091054937766ee87349f37137426d8c6e9f330ff46554f97821a3b3a70ac73502220eac70a85cb0b8e07cc1bc8ef89f2b1ccc21586f51eb93dbe74a8f6e9bab136c6ea4f5d8e6615947ae4f9398e634742b685cc9f2312e477a4f8f8cc619946374f8d8abe3bb2621c733085e3bdc6218ed09f170d5c7554f898872144c28687bb0a113e1e0ac815f1a613c1e0b28f069f0b1ab43578c729f07157c7824c9199221ca2746c2df1d193e063998f771ee601ac6cc4f7f83b23b4a7bec0fb1d5d3dee0b6816b18d93de60ee8ed29eef053c0a98d309eeb042c7674f73829e054c6384f71814a3dbe16282a49edb0e3c1c44d7f9afe1cd27b5c3571c053da601b8ec09ecf0aec32587329ecb08241058c6c9ec7199c3348c6e9ec335c428c8d1c9ebf2a7c5508dc7151229c453c4f5d8e6618fc7004ebb8e6a0cb41cc8eba9eb70d5c0fc8ea89eb32ba457f4f5795d22bea64bcadf1576325a7aaca9915513d4e78c8a8a9ea329d45454f4f94ea2a1a6c8ca5114cd33667268a3a9e1f289c51d4e4f944e2902728ce511c9d3c564c689a09e2f3c344bb4cff92c625da67ec96312f9339667289529e173c2c4984cf9922e24c2789cf0b12553c6e48b892a9e333c6478d8a769e3339bc78c8a689cdf33147378a52998b39346628a3c9c9b39347898cf919fa27c2726ce4d14513c4e7898cff1e2e26da789cf131e2a268a789cf111e26263a788cf0d1e2225e2786cf0d1e1e2592786cce51e1a2552672cced19ca2502676cf0b19da24b2785ccf51e1624626a0cd410e6d37e663b809500d2059c0334e35845e177c2f1822b1c693676301842718ee10fc6ce4c05980a30046fc4e49875e040a66ec3cb020133ce6798cdc9c7f33cc4528e3f1c9222f267accf319ea33644534dcd9b9a3642790cdcd1e413c7678e8f209e9b2c1c58b4f4b960a2c5a7a4cb0716293d1e5828b149e8b2b9457a4f4395ca2bca7a0cab319353cfe5498aa49e7b2a445524f3b95262a8a79cca9115453cde5378a829e6b291c52e4f3394922972798ca4914bd3cbe6738a32998726ac6614f2d935a330a795c98513313ca64c189989e4f26144cd4ceb92b625ba72ace55129933a672a894a99bb229467a4cf399e6337443e4cf390f2224a682cb651a0933ee5b28b689e4b3c9449a4ca79e4a24ca72acf251caa24da67bccf712353c967928ca719f633cc6748ceb11c93c9667b891e9e4733dc48e4d0596ce3412645cb5b191536465a58d909e432d246c84e87968e3a1a78fcb451d0d37365918dcc9e3b2c846e64e53963e394a725cb1d1ca5335658d8cd499372b0464d4cd7957e335a6e0cabd1b82392c5644dc19b822b5278dca651e33293c737ca39198b39345124ce793ee339a677c9f519dd33c64f98cf09c9f27bc67c4e4d99fa393472789ed198a27f2727ce4f141539367268a18998726f46614d039376340a680c9b91a0139464da8cfe99fb3c5c67e8e51136639bc4e14e519ca2274278bc99f1e2b262c789c9751e232584787c9511e1b24f4672c92919db3c2c48a4cf5917638fa785ce491e1633d467688dd11723392785c905120d39264518cd990f2223a66dc80d19b5391e4058cda9a0b34147238cd916e1391e7238b789a0b34147248cd916dd) (q (ReplayFast.packedGroup 6 0x3dfa85ec6052179437619f90dc9c630b7c11981dd1c6143ae87587309f2f0bb47cb4ed59daa1cca816c2b5205944fe25884db1d494216842893a99f33c8c67c513d99c61534654513b885211046a8513987921cda6dacdb518a614f468a5137819a1dac063513585d60bb46365131886244c2899c4010b6544c62b286f50c3144be2588e9ca25b18ec6f18d5708ce026c394512b8e6e3434894c3571d55449e5578cd6a24b013c760512385ca0b9c63651218096376a88fc09d014231b2651c09319461ca288ec0cb0eb203327a0cf411e85446e618873499db33b46728ba12042249288cca9b222f42bc5558dc0a22b24e46b0893aa22701446df51118e5234543d28e0ea21f0db439a510d916e037c45a510b9b26371439a4c9794961e445264f559eaa325a6b2c58d1ac9436686c872ca2130f1438d8730a20f036c25187289f573eac3974bdd97ba119c43b8cf311424244047888b19e92f76394888d012621dc5ee51058362032a881c45f084e43ba880c9731cf643fe4bd8990a1fb1cd41b68eb70f123ae287dc0a91ec943e6394888d17b943de39b87311a3e1cd4396836d05c60d641e48eac9f231bb47c850f58e5e150473b50f38e5e144465950f18bfa180463750ef8c02110472b504586aa4112736c9971cda25cc4bd50ed846a0e8c6fe50eb9d3e1d9c6a950e983da08cc7bc50e78e52150487150e581423b02809cc6d1c0e3b0281bd037202631ca871c7290c86101476d4de796122c2c7108de6a14b261c8528988a1c303f425e872aa1bf022c0468c6ca1bb0ccc19e873518e21af485f50dba15a2bba86cc373197d435e3228edea1ab1e0c7644f5b86e63d6a869c73506da3be275cc73506da3ae2868c73303c24322867c6450c7e3b22866cd691dfd432e13c878704ed43263998ec70eba3b2a863c1e118e1431603c8278992314dc2188ede9a7b34f464850c398fa0a2c63850c18dda3a7285fcc7d18e542f633390b8a1771cb475f87591cc542e62c58f8ca16f338c2854d5b8e5210146ad4d898ad2362285ac72b01fa3ac25dec0c9177a0312631ce6b14a9370e2da8dc318c631ca859c0d300e6032a726c731078e026482b4cf780f209ca708c4931c213f6606b80d90e813dfe11981ef1efd2fbe5f78c7097bb41cc67a4ecd8e663b343c98eee97c32f845ee8d2c99831ccc3769066a07f42ac72a8eec9e133c2481f4f679e123d9c6608a5b14da29547ec5029a052249c396872b1226408467b892f12853f567848fd49e833d9c7a04c9799823d9c64b4cd59e1233526e0cf671b813c8e8148f229ca33ff47284cdba0523ff466d8e4d148133c67fe8cf099df3ff46774f2f9ffa3cba653d029194d42c68148cf69e17336c8148f0a9e4b40a47924f1999b63ff48148f19150d33168148ffd19b6331266cccdb20523ff466c4f17a052336c78b4f11a052336c7884e6f99b640a47fe8e6f14cd3c4e66d90291e2533968148cdb19c933b68148cdb19d933d68148cdb19e933ce8148cdb19e53c368148cdb1e1a25f2675cce919d53d4e8148ffd19b63d4a78ecf091e3937367848dcc9e433c247904e539e12394a725cf091c953d166608f449e8733047a14cd79ece335a64dcf67156a326a857ccc115c142b66608ae2a157159c0f28732a153043c76750a798e238240f08304a1371ccc637909b0aba3802852c52f0a5631ca851c72f0a26337a850c73518e63e142b68dac9d331cac0cc8e98a13f1b4c6e74d6983e635a284ec571201d3b5676a87bd1da1426e2fc85fb18dd42661b6810d197d412e374904aa12f1ccc1188d311b3138d65258e351499425639b83731b9d3e463208f909a7b34f439750938e660ab46cc5091916e126c45a502b8e6629cc6e3902aa11f1cc4846c1af1d3d41ee584907b1615422e66d9029124e3392844c72d035e421e0888e629cfb39f451f8a231455421649c902109e61caa72ac5850b1231ba840c5130872141a7ffc5350e5d33a68148ce91ffe249472390811ca93ffe6538e549c8f40844884cc18e6e2b6c1718adca053236446d902919821cba814c0fd0e553c26784873699b7336c8148729080e391a7fecffd1ffe1cca7b3cab9156e3d9c841c64d0e51420667b8f24a0ff11a421e8e56a0fb1cc404781b320053fce0cf8ff31d3941ee36286c318e541e615982b90e813df60a78f7c9fa31cc40478fd0a0ef408c7d08c70a0eb07ac1408efea0e722dc06d88b498bb31747705071855a0a92837c46908d631ba806c63f201941b605b80b31ddd41ae32282ad0c753eee394849508023eec834c7ad1db53eee7dd8728a0cf1ccc2b38f9188623802831d0630f5a3e42832cba300863b027c8c72f0a223e42831c72f0a2212e471350618b5e317c2d6505f880e3b0282ec5471aad313e74e8c4f1ded3f0e39785411f8530b601c8ec0985f30bc6168edc9a9f38246a74c5d98ba3b8a82cc39720b1416e28b8cb2a0b30e2c1c450578e6206646ab50558e6e414e1ac8eaa9a930e646a4505183661cb2827ccbf17963d927fbcd1d1fed3f665358a7f151a3f62826cd1d18e6158c2da504b8cc21b8a824c7051d693fd67fa85b4a00b175c8025047844e31c2822c3510e81410e39881af1aa54106130825f1afd40fe5818f4d1faa40f65888b131b262bdc57e503b95fa2c3281cc93902c624ea81bc9870a3e) (ReplayFast.packedGroup 6 0x310e6218c7297f30c2c1838fab17f1483639880a51fb9482e39786f509763a726a1c4631a85361e3dd8d86a413195c31d4c2b98563452670c6f519c1481e8a1916aa40b190476f4fb788623eda80ccdcd1d0e40626c3cc0f1826480a861ca95152e407c8618d86a4071cd47c28ee91bba15b42608c72a40313046ee51ff9f8e10047174ec198fe31ca8eed1dd18e52e8e5d18ec0a3fb33646c851fb8492447a8fcca9505122a5a8fbc40123eb309476e51f38d6a1aec3a151f188c20fec76f51ef8b921eac2e651ed8e6206548f5c1a91aad47a62f686510c75402639881952011336e6e38a7099db144c2888fe10bba31ca80ccc8b1b6e40628b8c5411f66137c74e4f578e6a2bdc57e8f569e3f3c7c6db4f0988ba194c31d4e839d0632228e9d1d31e1145568e9915522e146ce4a791b319d93d9e8aa91d31ecd422e4a791b321153f568e98fd49b2345546c85157929e46cc8ab8cda9e6f455479b4daba2aa36aa785d1b31e153c668aa91b3129e455c78c4cc5a366253c6624cd9a366253c66c4f17a366253c78b4f11a366253c7884f13a3663c4a672d1b3129e3392679d1b319e52e864a78ba09e1b253c8d98f0c99d7253c6754ce9929e33a44ad89709ea745544a791b322ae3d4a645d1d3191536de8e98db6a3cf455453551e5929e25628f1c94f12ad47868aa8a6ca3bf19242038ede9f6f19247db51dd8ada3e4c3d585c8a3b7196c62fc40f0b8545ae66f916a985f30bc6888c7318be3b5a693c5751dd1386670c8d271ae13b060208ec09ae734246b94fcf8a223f3a767c0f91d9d45ae77b8efd1f5645aa5fcd0e11d392fd61838bf506062fe41834e6f929e45548d98cc51b22325c73751d99326257c67f51638756458a8ebc94f23663c4c5d08e4719c9475639b8e971b092ec60f7827697532ea45d88de09be715946f94c97992e28da8e9d1d30e6a2d543858b56a3a72d541d68b56a3a3260473651cf8e5e17442eb8d1d085a35cc6874c398d2e1a3c6904f879f0e30e464c4d0f9a2a1e9c6874feb98ae3faa6b9ce9d1ae63bda7bac0f91ee9473639b835f1d55472e07280c6a3932ec463851c78752323a8e2d0db1601470e2c7859118dd470629f90e29ca3078c6564f159e2a39428dec1e3237937e603b82371bf140b60cd902ca37f1cc40d8911f1aa546f61c7830aa3773d3c7aa51b98ada17228dbc27b0eca09f287cc731078e43e28dac73705ba0efc7c550f198de43c477650f98e6202948214cf5a36633d487c51b390ea328c43b51b1a15e290a848c737078246a267accf519e6424445051af8e6e0b741e08fb89be71ccc31f8df2a35b110c30e51a986be3a9a7c8d0ab03c63e426a8c07b1aa1431e8638d31235231c28d5c28500e63c0a8d4ce091d7942968708ef2a2e7296471d8a4b149a45cc51585df214a469e6808991134946961198c6c97b32f6463851a384e61e4c13a51a1a056445a8cec64123393e467c8873299cf39fc673519f81f20c0a5e1ceef17863b1a8cec4310c3134068ab8d009ca3455c7284d03a2ae340a796d1571e59330e8ab8cc2998b455c6624cd9a2ae3362737d1571cdd466e1c782d70615466613c8277059a35a42e64f0995ee1cd47fe8b011e123d345758fd515ce30c4588512f8e5e10c489751978e6206bc6a951958146012c7605193871a32328c8c731078245da8c7c1110651463613e8bbf04e5462e6dd835920c2101439551898f8e18ea6d2c6571b49461e37685ef0dc54616101918386e6374a8c0c0511fc5405e4ca8e6d1cf6405a8bfc051192942de6ab8c65216d45f668e8e2f08063f1a8bdc2e30e6d45e639b835f1d5545de398908f0ece410a8bac93909ea24ea8b9ca4b0bc629326f1c63f0b0e378a8b8d15715ee1cd467e8991134a34045158a3f14aa29ac53c8a891536445c7fe8b011e9a33fc78a8e511e1e36447a78f5515da2bf45898e4b1b9a322c80c8db71d0e33547abcb0d161e30c45738f56a2df2c2458586bf22a545b68378c6f0b1a18ea8b5d0e1060545a68a18f26a1c3438439751678c7e45828b2cc8318e52f5e5eb830aa2c71cd408890d2a2c319446e44db3949636cc526515f8362354a8aec72d035e34ea8adc49f094a37128acc6fd0a2a141a8abc9b1228626ba792cf25124e24ba8aaca6314c208e42fb8732a2a72c2486e8b0aa2a334c413d514f82aa05443a0514d8852395a8a5c7430a2a1bcc77b51498e5e1bb4659512f8e5e1bb42a0912ea28f13842718e9ca24732c48918ece98cb1cc46328d569a87350c3984ce7989e31ca650c55d19423bb27a2cc9904f533c63828eb51f9e142a856cce3035e1422739ca9b153a39cc5428f4e9b17189c6c54c3982b605846984f278e6237a43b58e9e9e573cac7938987131225fc3bf897298771cbc3758c3a9db73b6c61c8ede9f7f3efc3974c9b993642b27a1cc9b1e8534066808cf0994f329c4a34f259e4a2522856d0ad1e893ff68568af09b83370454c8aac99df33bc7fe8ce7146945166778a30a15f33bc5174dc19b8242ba66bcab119ad450e8a1872f0a8e068c39451438e56151439750e99d2e31b474690e89887310c39751318c9244c27adcf5b0e6d3df67be872aa13b161484e5063a0c61cba82ec53720b937be6f787369f07198c7c14f6983fe3da28a0c2d903de3de27c5c73703fa3e2a7bfc1fb05d6)))) (q (q (ReplayFast.packedGroup 6 0x25cc2188b190e6a39a4651809d0c760b345ca911f23f644ac5f48a23145628fc62891431efa3a7c8c687050dbe386a8c6ca85247a296493b8a8d1ebe449c5738f3f1e82288c395872f1cf610c44ae89132186463460985131c7a46cc8aa8a71071e0c0c8708e1ca31b1cd438286df07020e0c62b918d1c4642fa628c72f0e5210c43248d151dbe10043978c51060643843768e9ca3db47b47ee8d1b1b5e41740b8912b033645ac5fc8a230a22144c7168a2b147e454c5f58be917f60b348fb4bfb950a48f452c9277151a3d7c8938f3f1e82244c3958bfb0e82486c8fc91b322aa29c464c83831dfd454e0d98e6b14b239ec57b8a371962012c8a982c11bce4a128a9ca591cf62bdc5de915325092e56398872b172a03e40b78ecf24a604fc8a191df1d61337e396872b05ba0d6438a873122123aac104820b19624832749ce0d1f45428e395872d22121c5483e4d438c82350c8f44c9199e633d4450888d0c824822629cca30c7533860358efa9bc7164c755521ba43622da76ac42f1da93e0e68e8f93081a3492930c72d24c2442438a907d0e55335e54d8cd6a4c31cdc16e87290e5e10c437a92610e6e1cb41b687351f06161c31f8e6922121cac6f18ce118a614dc64890a3189e3a742008c731d2647fa629c731241a05bc0b88f6520a93a4e3378d869bc707f48e652618e521cdc396836d0e6a1cac31f8e690e5e1bd4218926108c6378c29b8e931922477c32786550e1e314c200835919bd498639b872d22120db4397863f0b0e1ca439881b324c210c47db87351f0639a478791610c7631a4166864f046a1984382870d1b6a30147748d69219a09ec1c18d511d3e31bc8a191f09d07451452150b98342464a7c7cf8f217231ba85ac8b71ace22d2787c72f08621bd47874ce188621bd431f856508c2117c63784b519c23bd42378e2d0b65482622e920899bf1cac6738e9d19be361c85a8ced1fc219bc7414f0f9946118422f8c6f096a3a748a18daf0e59349e39a87031a4d4a16489888b19ea33e4395872d2042490491d897323b24a1490e8f1514563c3c72791e71b2249dc73992349917322c6824d878e6a361c60a5285911633d491d895d19fd2f763988cf517ba400c4455283a2024872940ccf31e3549fe521927d94b2479293dcaed15fa2c4c7258dcd191649ec6825265a4ca29e2846d08d0e613f5e5478f511fad489e397895d1cf6489a93dce8719aa364c5865279a4ee2a3279bc235193209e267dca8f153d3a3e162807922393a5674a8e8e99df393c735923c9daf1ebc76b5123972a2e4c8914ca18b1630246504f2d9e5a33ba661ccc319dd3cbe6618f2e9917322c67d51e1a3c23cda93bd1e114fd47968f08a7c994f329c8f24f259e4a4792681c9a91a05478e4a291e2a3330eb43858734a41f342490751cfa39e1ca2617cc2f0e65432e8659198a3e347c43944d439946350a8b1d1630e69477e8ef8728a3170d5c8c55185a30a1cda93ad17b07923ab281fcc07181240fa939d143034948fe2fa923e9c330b9c70c4fb79f6e1cca687cd0f0e51426684c872ca28308cc8a04cd3a1c2334a739ce73205549c619b83391a1549be2f385e51fc13f5e54f8a9b1fad47ce8f98b0a99c3338439752338e5638d407d9232a46f48dc584526d8d6a2c2a648cc910e5149ae2618506a4d3117c2308c6e9dd710ec30e4c5598aa3baa5d0cba119f936d66da8728a45b449c91650199c96335480c4e3f9c7e335a757ceaf0eaa3ac2933d1431d6540a681491e2a3cf295c8f3526594564922931ce7b1321310e6848c4f188549867db87952261497e45b80e51169315e1858773060940ce01a9032a43722d4073921a98a33eac1c78d729dc33e2475a8c729c371cbc3768e1b1dc2314462b8e1ca4bb1ec4649525b99c64172663c07b198d452e3978431095612b48a5872ea067061c8195259a16e450c77b52579c1a171a719cb091616371419f833d1c653b4e10d8ed2a4ab1cc48758ca9012e32c28fbcf9323ee171a929c7311b5e3c9c0b7911ea143327477050c5858a431260acc15181e304c8505251867a0c2a927cffd160149360d68bbca46b2a3488b8f3f1ebe2bac7a0912715fa3d1c91a4c2b98563b7a86ec6bf21b948ee489872b0e5a249c810923aa4971cc47038cb698c7318c8f35249947e48f291cc2c52471491e54a8a9705120a343a05245846232647815221946e39ac9105243934e340a920c94323c548fe215907ea47b29548f34d019322340291dcf1b17413a16742803d0b593af61118ebca47301d413951ff8c9247fa680ca3f134a34045155237a4322c2a91ad0db161a2c0466a8b111c964062919c72b149638d4106820f029e3ac2918cba112d148be7b98d78a45b326c88b91d2a4572e8467f4db789821afc6ee4e879d0e36da914ca2d147d489e67f8f14a44b445c5158a9b147e2a24911ca5523ce29e2910ca3f1ecd47664b491d8a43f320c71e51d992e644044bd91d8a43b2694680518d84fa46345f7521b81d21d02769c1ed1da52fee1cb8bfb04f93f5604f807501893f5e7a18cd71e8e436c7eb8fd4a4330cf419f8c70a3ff34748ff5217880216ba66dcf59161939ce53d8a891ce6336c54d4f69809602347b44e1982d63dd270bce171c31485625b8efca4273c3c6c84ed58c423b52908cbbd18e1483e39785411f86) (q (ReplayFast.packedGroup 6 0x327c54a4b9797362e5c81c5289973e2e7481c4ef98b46288a943d2870e6d2fb65f48bed1df14a1e39682a1054608241058715182b1cc480590429a0b011406a80d0a46b35c46dc8d249ae730ac6b94ea986ae3aa28e3d1c719313f5e3998a731b8e3f5a5ecce6323f22f62727c2df2255327e54b901f193d418e39786eb20c5494e929872ea3e301246964e418e5a06cc7204d51849a09441854c058e5a31b4736804b025e37826dad0ab1fe931a639982ad00d23bba787c1271ac5477e3d385b0a4a710b473f528589e231ca8fcce63175632fa90dc6eb0dc547de3988cb1223e3f725fdc73705ea39728a9c73706ae0b747554bf98e361cc28b5cdbb1d55426e39787330dda1ca47da8431225e118422f909a9beb3a5c6fa4f019c7234b47808c709d3b1c1469050bf81b20b040654f0d9e1a487282dcd3d20b61cba5f7cbd317dd38761608ec4a183430439750dfa1be31b40258c94988330ac62051558e5a3dcc6388109217546ce08881bb0309463670685c29e0b347c6378d4b1e093a7e1ac919e9efb1cb41b980511d2131462c3917ca4df1cbc77b926f19cd2e568a181991dbd2efe3988e07177d34ce39881991a65435639990d51d9540d6791872d124e24bc81a51ed92ce260480b4bbf8e6206646545137973a2e5c0398d3104f12eee5dd9137178a2f047654bbb97762efc7654cdf8e5210c43208d14a4c708cc0f78efe9df70a1403980d31df53c3667a8f23125e49044b48f0d24c61cba8b1c73503de0bac8b14e198e6e0d6470c4ea78e6e0d9c1a98ea69bdf1cdc1758deea267175c89951f3a3e62c22757ceaf0e55340e8bd82dd0dc539b66368f65232949e61b68d409c3f146c7b04f678e6e0b541b68eac9daf288c9094f958e6617d47ca50838562420a7c6c5711f193f5e8f28f3b1fad434e17490d2a07324e449d872d20723b5a5eac07b091e03125e7cbcf17aa42ea66ccd3121913bd639786eb1de9481e90387369b231cc40d8900b1aa5474e3948649080a3b7279fd1751c65411e1149046a44315747fa4bd797ae0c0a919cc9d1a7139366718e4c9c7736ac79c5111885244427e6c1a91f993a460dd8e909a271bb4689522d898644fa5efc10d21322f7c75f5173878e3a9a6c6c649080a363275cc73502223ae276bc15d18e132be2c68caea24703dc0839122a01b403476b4c25837634ea8e7c73515f2364c81d4d5b8e5210c46ad4ed79a26344476b4bd397a62f6c85d4e4d993a32fa81ad0351c8e4902648c0d91d89412e58c8e4a9acb18fc6b2863aa1ff259c87f921ca06b33e481a91e2a4db49b4584509d8cd642726d6cee90f7636b293fd0af24fd453e7068d5c9fab06cc7ea4bf397e6453a5eece690e2a2f72734ce690e6d2f763968bdd06da1cda80ecb99172e2e6c80e4bdd97ba1cdc2f990a29d3329648f04bdd8e5a1cdc2f987350e0a1cac398872f0dda1b8c89c917b20aa164c5ee85750ca23e8c83e87290c8244ec74c84311a3e18e41518c171dbe06cc82e4bdd8e621cac39a87050be61cbc37691390dc645ec82a859306e62c645a18bdd0e621cd4382872f0be644e48258ae7163232425eecbdd0c7218dc15181b31c9a355c3949143086239fc62791cf1a1e30947c94bdd933a1cbc73d8973122642c4792895d12d625fc4ca92430e5640845ee8cf92482259c880921d228a33a47948f2d06e628dc5218f3112f6288c8b991e1145648b291dcf151cf61cba78bc72f1e2e39ec78a4c25984a171a5eec73103662f72648c72b06b20db439a87050dda1b8c7018593124e0dcc0fe8c91247626744ae9227133a1cac8108913216224bc92089731e4a25b44bf90172486259c880921d228a33a47958f2d146e290c7988a2d1c76478451f83590e6a1c1437686e31c0607f455385930e221c3473d8b4315ee2a149198ce3146e28fc5538af70e6a2674489872b1cd618fc910923d16122c2c93b86bf0d7a2a3479f8f5f1e82449c8e991171ce6364466c8731011e415a66cc7291116482471e8cd8a4672a142c98705168641249198f6716122c2c35d86b50cf61af433c8cf10a16302c2878fe11b72387c2e64cd991423362916caa7192248b491d9226a45b2a14511922d19de49e479e522d944633bc90992771ce62a347af922ca40f0b748954cf7811e415a6a1c73102e202746a95213946e39ac9094ced8bb633b28fdc96722013a6668f846123d13a167428e989c33082416f8eaaa44f25cc913526180ea3c0a851d1090e560d6416e872d1d56164c85187290c92498470c87150e62372c87d8ca323f6350c31d911f059a2fa41d18cf6a4c31cac16e83590e5e428c394843122121cb41b68eab0b261cd41b98e690e2a49842ba92070e6208241058cb12419481e8b38651194617346d78e2d240d498639683731cd628dc48990b11e4a1cac93082dd06b225744b590212146222c67a8cf92482259c4c08e6d19d23cac39791011a063cb479a8715133a48748a28a4314b247843988e7b12e61ca4218864922120db4755859316321cd41b883671cd22b9c5428cdf154e482445081b323da1cb438a873119be428c39491090e5649841ac82dd06da3aac2c9864906e648240d988a1154e39ac51b891321623c944ae896b2042222c67a8cf92482259c4c08e6d19d23cac39791011a063cb479a899d243a45145218a5923c2) (ReplayFast.packedGroup 6 0x1c543988e170e5a06cc2ff8bcd0da21b3c7348ba5238e1ca404785910e06458438687170c7a33dc6ab872b22861cbc1fe8f991fc238342058d2f197e38e464e85071bca12dc2788ef0a02f2e942ff8bcd238e223467a8e17206a25cc7918f2512da25fc80b8ce91e561c544ce92431e5a1cc439681b30ca22c6449386d10d9e1ca404790731cd615d43818bff1802174c2eb85d10b7a40dc51b8f351956308460d8d6522c21c3438b8a730b3a168467b8d571b56288c395891122861cbc4ae90af1c5a35b44b38a431c5634748808a5915ce10ec6268fc1243a1874283854b210a28ac61e86930cfe228466291571cde339c57b8b0b23ce29ec7eb86db168532ae70b85bb179a16442ff8cab174a17fc5e691c7111a33d470b903512e63c8c792896d12fe405c6748f2b0e2a26749218f2d1cd616f451b8f350e5a1cdc49386d10d9e1ca48398c03180241bc60c88a123ae476490e9145148629648f092270876347426085d30e6206cc047870d0e2e3d846788cf71aae1cac8a18fef0e5e12dc62c8e60a44f1cc439681b30b7a175c58c86d11cd2023c4ce85750ca21c0c2ff861d0e1a1c5c67b8d570e56450c39792271c5a324c7098a2d0a0e38ac6888dbb1df21a4c33f8ae71d5a484c6778af716160b7453d8b431fad32ae8b0859f1955316662c8ef09c2f385c2ff8651179a1cdc5d291c70e521c542c887110e1a1c5c3968731011e15d438181b31fba400c6ab872b0e5e450c1fe8da71c2636ec2ce8f6722c230742e18fa300a2367c6d08d1d1a8a39347e04da78b9e1734706840f06e643646e98bcb2301476e64e90d899e317442eb8cf10e5d313621d8d8b0c39384e2ea8e13189a347421d8fc10c3a31646c5518184323a5c5db91809c2f17fc3288bcd0e6e2e9438a8731238e1ca40478591183e1c5c2ba85cf0ba2175c2e187310e061cb40d98fa300a2374c86c872f043232746788e2d17aa141a5d2c7370e2a1cc41e485ff179a471c39487150e62023c5d290430e592e9638a87310bfe2f348e387290e6e0f2438a8731011e31945d287150e6206c439b8cf7011e31d40b38e8d0e5e402c0b285ff00f22f342c885750ca2450c8958e170e2a1cc4047873718ea402c0d885ff00f22f342c885750ca22ffc600820117d6476c2e1872d1c1a30740628ddb1aca02cc05b82631b31385e6e9916b1c2e1cac1fe8737189a307c6d34e179c2e347476982331ff13b4e63a8e8d0b2219447698bff180238342078c1d018a35941388f790e653b4e2e190e91da642ac39985ed0c7e403270bc5cf0b9a38342078e16a38f190c23091609ff31ccc3768ed49c2f08740624ba58e2a1cc40d8873719ee1cac1fe808f18ea059c746900b02ca01e42c886511cd21b3c36892930e5a08046868beb17ce355c7568dbb06a22e940ce81970e5e1cac38685750ca21c0c2ff85d31c2e35b468e8ff91f561bb4864873304c6471a7fccff919652e966928fc70b5e38342078645018a376c05982631b313fe661e8c350c3935b68a1872b096e3fbc75084ed1cc13e7e88b8dc715354a56398900b22ed413e8bd8fb8979b1cb42ff86510e2a18d431c8bcd209e4a5439880a50e6e0f1c2c885750e0648340d98f9f1aae383460b840b081e450c64a8d6d06e60dc41b38f931db610ec16280b3016e03647fc861d1fc60a34310826f1b314a568278bcd0c721c543988737078e16442ba92951c1a103c396920d036602946ab91431ada0db46cf52959f3e1cb26cfc4c11b52367c36c8fea9adb029439681b3078e32fc5e58d6d053a3d945db8fe29adb32746e78d6d062a333a827cbcd183e19442c88715209e1cda6d3c5750b860dcc396504f8aea170c1018731078e374c2e183730e592f365e687150c6a17fc32887370c72413c60f87310e5a1b3c3868711078e16442ba870318ea02943978da72526175c2e885bd0412305477084430a9618746498d8b1a7d2f3638a86350ca21cdc31c904f183e1cc43968e690e1a1c441e385910aea1c0c63a80a51fba06cc3978d572286369c2eb85bd1c2e4a4c1048c15179a1a1c36c92750a0e389c1ac843b252a1caa5e6cc75041232c414f829b053a07f439681b3078e17fc37191871f561ccc5e68733036602945db8bb51f5a32ec6918d9903c22f146388c811a7e2e947754bcd9eca2f345e58bc91d5a47e41ac8dbb0e5632bc8558df717862fbc7635295896e3472949ce691ba5369e39883c70b2219448c28d24a09f1cc439683c70b2215d43288f9f182e16ec052904f1f4a36ec1ab8da69f3f1cc41e38f9f1f321ca483e872aa09f1cc41e3859104060a742e585cd1c1a103c3968e691fc63f740d98bb7209d4a4605780b11ddd4a3e6869152a51b456c8f950958e6e081484a528b8e6e0db41748eaca35307f48d44c8f8776323a843c72d06da421a8efd1df0b6946de6b48575236d323e1618c8e9d5f1cac07d814f1d5d395e21284371cad3e7e2c48f9e9c3f34746924dfda21237f2786d1430a6e37a2653cca712723c94858891312221de449d4ce599ca3c325efcbdf0e5931ae6358e1e9b5336a439a4c25984a1cb2869d0d30e693e363318f8ca2e745cc39b4e919d221cb2891cb8f224546a68d48736a1730ae485c4ed59daa1cca6f9cdf30e653bee0358efaa0ff181c83f4bd599c62f5284ec5f9213932866018ca0993f))) (q (ReplayFast.packedGroup 6 0x3fbc73c872b18ee34f40348bb50e5e1ca46a984050a82338c6e8850498ef31dc1568c1c98ef1ccc63b8d99050e3b948558e0f1ddd2ede3968731172643ec10587331a0e0b541b6859304063494706878f036648346ab8bb5176e2f846ed8fe317e20a5c1638d991d5a2f1482282931e01477e396878f23be164c1018d1d1a4a303c6398c27184631f47488b9304161ccc6838c7705aa4a6c396836d253238347cd8b9304161ccc6838c7705aa07f43c7859323b639e42d785b1210642ac397922d18de157c62d8d8f17853e6e2e68d690ae215d434c8c6f1f3648e46ea8ea500ea0b141d2831b0622438413d8ebf1ac60d547c351df8e560d647b34c0f9d222e4c10587331a0e0b542c9820303fa347494c92970f1e303c2b68f930d26476c73c872b23be31dc2ad8c6f227e1cba8efd1df1dca1ca4143806921253076841918b0e51305e2c982031a3a34942058f930406164c6928c1705aa07f43c7859323b618d42d74e918b26080c68e872d1a4a38343c78f652132338c7488c1d0816307c7c981b30e6239e43958ca50a6a1cba748ce910f1e164c0fe82d523b6347482885b50c7e080c74887c303fa34742c9929720a21e3c3968e790e560b548ed8d1918e63b947f7835506da34947068f65021a3afc5fb869317be426463c929b25321ccc1438fff040634742c98d251c1a42640dd872c9fff1ccc67185050a163ffc03d8c6f1dda090430d8f0305860af439787411fa6145c1c88d48a0a33a443c78593040607f439682d51fde0d541b68d1d1a4a38347b2810d1d7e2fdc8ed869321322f7c63c929b20a216946118e2f18e61ccc2ad8c6f03763ffa828c2030b2634746928e0d1eca426482881fd0f1e164c101872d05aa3a448ed8d1d0b5e420c7e38733215639e47f7835506da34947068f65021a3afc5fb869317be426463c929b25323e5c6198c6f0abe365c62d8c7d184e363c1188bc29f2f1ccc1aa8ce3046214140bb81bd1f2e326417d8ec6a0a341443984fff99c630cc2824bc38e562f0c7ff8e091d4243841824d8f9f560e3c3714c3380f6110416281bf24893a462c9820303fa34746928e0d1eca4264671872d06da2f7c16a929b0f1e3e4c2e68c231ad215d434c8e91037e0b14282807b18663eac6c786730cea16c26c7cd8f1b763d9a6c7cfc71b1e16c43999083215608c48d18ecd1d8e0e64188827f208a3542619c593040634742e686990aea15c46b48c3325371a4434a85cc9867164c10182c51a3a34947c9840b0e5a0db494c8e0d18f23a4484c8c6f19c6141403d8c330dc609141d08272a5331a3434485cca52f1a1434085cc9b93195c6e44e938e5a35e47498e62a2ab07e46784b9d80a236525cfcb9f173a2e641b6915497df3a347dc4e0f9f560e3c68f8e9ca28308248a05069a0d2383a6fbc3c919154366396805121b1389639785411c4938063998e0121453bae06a804701a144967038c6d1d2e00d48924e01a1563802701c3591c053d863e392089e6747b49214d5d9c1a087c6ae4e578c0e395a798cf311e66325c5215029a0521c548fd4baf8cae15c48e185c29e3733d478d4c6b8baa174c6358baf1ec1485e2888e2d242d4036069807301a1487668e9217a42e41325cdcb9f173633643994fd7a266175c2008fd6a3f71cc44ce91fb24393fe649792409da71ccc64c90c8a2231ca4320845f22214a1e9438f9c9d7b2e7c5cd8ebca11b05a48465205a40a1ca26d8c7291c2236c2726ccf319ea367e4508da5111947a632091e89b4f25fc4ca5249946e39ac92450678e521ccc8338fb521453b068ba8ec09d7b34c40ef8ebc9c2f103470b51618c864582614cc290b99400e39680510e5a04341bb8cbea4271cac2028ea09df3055c278872a9c2738347348cbea1ab1ccc69890d498b31cb469891f9008a0dc47c38d78a07f19ac2b8903e9a1f10b46874fef9cd23ab28e5c0452395345e1c78d16a43f4434812921f207133c61ab8373069d489e39982311f4131260a78eb2a25344a439b4e5b871e396c0f186b1061931166228c48a3b30e3c90c92511ac603ec638525183c249428ebc73318330e3c83b4fd78f7e16ba624cc491c4d479e884928a9cdf1ccc7d581e31d99460e0fc9182a2af33d47b4888a984b1cb40258c249a2f0e8468b4c2d83fe30b2662c7291f6a150421887b323a530f639b8e971f5d4726025872c97b72f6c8e45101815a02ac7774d6d8876188430e4d659f123ad46fd91dc98371cdc74b8dce99571cb4731875b1af13b068128ec120713bc665883889b5b36b439a5271a4e23f628fdc1690e5e25748fd4c8d833a3232878cc6f0ade43c26f2c0f905b60c1a64fce9b18fa327a7ccc72f0dda10c477b4bd58e660ab484b51db9b7639a47564ecf82de3b3a610cfc11a392e960228c94a5270b2c74551818f7e16ca67bc3591ecd405e1b383710e81396674b8e589c2f175c69251c798da3a347674d358e6608cc0ee8e0b1a6a4322705c1dd1c15353e39a82d51a9d403e72a900e979b164432885ff1806300438a8731179a471c394808f0e6e385c39681b3202e33dc8378c1d1a4a014486c871721d62f2c8c0929299ef33dc80b87150e62385c39681b30bfe19445e687370da21b3c5d291c70e52023c2c887031842307c8b08d250e1a1c5c31e805123b61cbc7f092930a0e142c10c8bd499ef) (q (ReplayFast.packedGroup 6 0x3cd46d58a851e723d046d39243236249f45468a9f224e436c57b8b011e9a1cc40d987331af22e9c4888cf912f6469c5158a3f247a40ac88b8aeb15fa40f458c8e4b1b9a322c7438cd5161a3d5c7198f55172e42025ddc5cd059a1cc40d982dd0e6617247068d7917763f3439881b3202a023c83680c89f9b3f343948643059a10145e08d831b761b2c18592510d7643745ed8db91b7e127c29f8ca321c53f367e6872a9abf450c6af50819e9e3c5c76b4ba785ba3f361ac815323b12e6e80a808f21d641b45cd817121bd2ebe7c682dd22121cb47c787310e660e3c3828c03180e302478290ab0cd615c463d8da5046a1ca48648285050609fc5d78e69213e3fbc1ac835106aa3f34875816f19621cbc5d38cbf1c72327465e8ee72102045c86e8cdd19a60c125d7c6570e0a163c6018c0718123c146a5866b0ae236a45d791ef1f06165421c8dc909161c343888c6b0a11447616e91091806301c6048f050b1e15c41ab8fef223a166c8f7511d8e6615c48848f8d05ba1cb439883571fde1c146048c030b1e3e3c3358c071e0a42ac1c7830b046a36b4928911d193a32b48708c7b036616a42cd85a70b9a17241668e0d177635e490c8f7302c62e8c7508cb122d13e366048c031a963e327c7cf8f213a0e3c3994f8f8e5a300c6038c091e0a352c335857118f642747c787150e661c148559109046a345c7788da50cae1ca48648287235a1cc480a819d24c53bc639891090e66345c0b783a105d208d4778836d224206cc3b0804b014201cc65f8dbf1c72355c1898ba920da0c1462b8d3119a23b2a890c73103660db4174910923ee447c02591211aa6355c5f08cbf1c720e1c8368c9d062644741828c5706aa334c9398e49034d3afe1c78ef0a34b08dc8d2510fa2f6198472e910f0e6d4056398808f20293a9639b83c705ba309a6eac3a92525463e1b6918ea4730efc94c4e73950a39ca5e1ce99192e47826c7d2812455316e93e91e5192f325c51f522d99fe3c5265dc079197533360268ccc98871cbc39984310dda10046215083a28614d46f44f098c863c22876c16921d93aa616a836b03f23aa27cdc3c105ba0d3a5d5d08917564572728d0e109760e3c72852998e6e3d946f84c278e6e3d9482a4ba581aa2e928f1c4071ad5461639b83c7230933d667a91e3124e3c6a607c731014a06cc6a94f018e5e39ec8d34f9d8e5a01440d98e38998749047238cf298bf48ac7238cfe9ff71b247fd5263846a0e841b681b3252605bc0b89262a1b31cb40d990d89b23328c6c84bff97fe470c62f51df9e3648aa665c051199533b66768fcea4c7498c696cf871cc634b408480451a61498e39692631dfe31b418e91dea29b117c8a64c1d8b2607e43288c289783101432185ae9f431ccc11890971f422f046384cf399e6478c49392809dcb33e49188ee512213cce6758f32a42f144c90b4f0b97e23c2a8f2ca5b23c949de52d9276a3c3296c8f04f3194b249da8a2d145148942be8578f30994f329c4b54ce9994e33a2792cf2512d5455e792896c99fb3c94674508ba11633f267fd08b19fd33e6845896899eb33d467c4f2399ea3c8a679ccf319f140d67b58736989745ec6254bef97de1cda5d7cc09175d33c60fc8cf0a51f4a3c39b50f1a38643c2807cc09201d37d66fa8736a3eb47d439a4e899d121cda5cecb9d0e59395e2348e56a11b4234398528784624a1a6dbcdb70e6939be3768e6e9a2f08d468b5183a3061cda949c1b925253b3e1738ecea35346a439b4ba3814207fc5d14d5d9cd235725cfcb9f0e5941a683487289d7b07a475e4f8d8b0a3e32726c7151c992f1674e87349c9b1cdc72681fd055e249c653872d0e6226741e38bc5206a455c60e895d198625ac9218ddb1f3a4a52707c6611d3939364938ca71c9a40d4707896d0e2a2674661924312ba47b2634cc6918d92f164ce8927194e383c4b68cc3248625748f64f339e563ccc6614bf199e63c8a7cec2431f39376e4b98e7b1b4d383e674896d1e5530766748f2b12ba25aa6e8d1431db531de09e8eb29cf349746b24deb821a37aa91dc72f086243025dbc73720b22eda788cf112475349e734836d1aa9312e16a8c4b1a8948be3968335067a0cec3a081bf177a48ba625cc4b1a4d47d636786b51a4d308e61191f49a17342c64a4e719cd23a22852cd3d2149497e886925f1ce238f2868d0d10e65460668e9181243944767f7911ca1a30a048684bb7a02e411475651df809632fa88ec6a71dc60ccc1854b9b8e5a1ccc11a8b9b21920a0c13f911d07122f245e58303060a0d548ef8c59035a06fc82251df8ae22f4a88ec261073e09a488e80d71a1641145eb4bd397a60cfc1988e691b594a1e1569286982f35c46dc85cca1f7164c0fe863a99b31ccc11a8cd8a0572a148154e8986b23a2294dcdbb06ae16d2614cc290b85482e397842f24153f1e39484051db53b96810872ca1db442487652979946118c6a94e91861e399a8d6c70923593e4e32491329a0f341c2c9820303fa34743968d250f1e3e4c6838e9105aa164c10181fd1a3a4a5c692878f0f863b9461191db1f8d3e4e7c98c231f8e36ec7b34ee598e615847728d110c62091c16292609a0f3a445c9820b0e66341c16a85930406347494d92971a4a38343c790fb182e477a87dc73121f645745db840d1f06103c63986930f86) (ReplayFast.packedGroup 6 0x2bac79451d9946e39ac79a4d779e82449c7b7cf47238a422e78e8b1119162ffe7258f1e9e93182c3068ff49b832a6c6e04ffd9ffa3d2274acffd1605436e86d8f489e53436c5814f3d951a3cf267eccfd1e5133a66748f2899d733ac7944f2b99fa3caa85dcce91e553c765a18f1c9e432d0c7904f1f96863c7a655ccab2175310e3d38c42991f0ea46474e8b86d23a2a5c8cb911d2946d667991b4980330045ff4c8d8772323285cc3b7217145362fa914c9d533aa439b4cf999f2422a73ece7d18ad33e667a8cf8a48340c47fb4f0b9e1649028cacdab1e7533861488ce0a493288c9244baf8cb6172a610cd251c26173275ac7091d6a308290ec6432439387e32885871c3d456e31e8ff49f931cac2018fc8a17742ec6bc8e6923194a3694684a122b548e66dd8eac985b012c6164b8d86a20d9c7564dd586e23752646c35507260ae46464e8b874a3a2a7c6d0ab060940361648051201949de03a8cca9b6b32c468b50cf86ae36ec6284c8f837a323a8c7c2d5075607ac197918e999315b42e88cc8a4ff288c51b8e6b24fd314631f8c509d831ccc11a838f21a22e5c9448ec10572475a760c5870e6608d449c8b9725123b0481c8f8719b2174403590cf1b69492651592489833407460c50b986ba42e266dd22d1dad3d567aa8cdaa36f34c48db4c699e26317c6344c07980e3b5a8b2d02522ea45927afca851ebe3cc45464c97950a3cf479c8a8d1b8e29c462d4f319e62325c93b50c3916e12a445a4e9580f20b1474a51b99a3a46e46395117a22e2c245858a9b0d7e0cfc8614c57946e3a0c62b51cba39634c27bdd26d2169318e5168a3f18c53c367888ed69f031cac7c08eb298af39ac93e4e898e6e0db416a8e88a2cb459481c4e739ce6445a8ddc73314e6371c8dd4c699e2a3b5a60ec57518393a7e6dd928aa07f338c75a4d8f8e5624448128d8e97671c0c8c34eed8dda17bc30c4cdf8e0a3592604cba11e013ad63848eb498ab383464e8d78988f311c62a4d899cd20dcc2e64d7385ba44a2603cbef1e2948f691e9276a17b191c2e985ae9a271ccc2f78d129cfb3a0c73e4f3f972e3cfa62dca2b18b546d6918921f19f147be9188ba09ce312444504c5ba28a316a5f7c95d24552e3e0fe82a91ee1399639b82e91cc9414e39b82dd20a549968d392649d8f1ccc0f1838f1d8d47963968f771bc1456e8ad910b094e47ca73ed27d1cfa47925c9cb93171e2fba689cd130e653abe39583591d5d353e39a836d1a9d3e3e88690389a97376c4af91ec99e30b74678517f836645fa6fec2351bf93b7639883c3181d3066395873306b23abc60c51078e52441c2168edca1db36ec7b34c039806427439990ed2212352c16e85851f1e15c473891ef23b646d485e8c072212352c84e8733047a0b741c78c7b180616147c785711ce247bc6b98389233219ac04c86571b961cbc2e58eb51f1210346c48c72980f2f043944c038e2a1cc2738d0bd1a963e3c3978e71213a1ccc87685d50ba617442eb909d0e660e3c11e8c03180e30243828e2d1dc215443d8854b1926398468e8cb31a7a10b439482ad1dde42ac7824e718e2a1cc285ecd4b213a1ccc11e85851f1e42f416e857122121cac73891ef19be3bb439586e117653bb6776872b213a1ccc1c7823d05ba31ec302903f1d3e31a2776c6e10e5217442eb909d0e660e3c2c2866b0ae231ec776903f0b2a166462b872f1e1a35ac2168c730d7e3dec1c4919906223ba27bdccb11ef61cc42a690489e1b14dc7868cb10e612ece66f8359213a1ccc1c7823d05ba442463d903f1d3e31b45d98eef05323aaa66fc2dd06b244241058eaa9f1f1cb47c78d4b19be442463d8f8d171a2e3c91c4f8d8e2a3e327c7cf8f0e5a352c85e8cdf0c0a40fc2c285710cd61c1484e8733047a0b748848c7b175e2e3c1059065232a012c84f8ee91dc636a464e82c51ede41c432282a705561ca42038d77071e0b741ac8c5723b249349174d778e5635dc6ba87150b5e1cc468e8dbf0e5e10b488e4baf98f644243968cdf0e2a3e3288ec4a31db92eb67e38bac9f1b1cc46588fdc9f1f46d46a54cdf9a96029438a87309ae744241c28cb10416427a6e5cce30a9a354a807d253240542f62b890bc9a97442439687150e6230246018d4b201e372c0d7816921d61ca4397908f2286328c36d90ed0e6619042188d7319bd403e38a8c03180e30246a5866b0ae2403c3968f8f0e0a25cc6018c0718123c14855858f1a9619ac2b8910918f61ccc1c78f8d223a36245d78dad0e621cb45d781b3223a3e3416e91091f1e1ccc1c78c03180e302478290ab0b1e352c335857118f63fbc8ed83590e5632fc2dc8bc1046a2e6c3944cbfa2120b743988fef06b21cac8ed86d11cd206cc38290ab197e32747738bd3179e2f1c65e811719ba334a5e9c30517a636dc19e8d0b0e6206cc88485950bae347489686db0e1a450c9378c6b186a141a685c5cb17823834394808f1a1532fe7348731036632fc709804b1a4a47dc2ca8c531a3536b66d68da91dc6327411a8dc717761ccc11a873103660b7463d8b9a97772eec2cc85971a3a1c148848c0b0e52190c39881b3154e40dc328843b225a357c30e503798fe40dc39881b30e52222c71e8cc3009632c479392971ba1330e5738a731cd628dc511899d11422fc467e8927125e330c8ab8f2b1e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc7c081dd252131269488c4919b144f638a8df50e561cc40cc908d2496437c89e86571c2e337c60ccfef06b21cda6f8c10906620ca2925c7150e62492c1e08736a4971cd492585931be1492e39987350e6e0e846fe87150e621ccc6fa872b0e6e066411a90df0cae492c651928b1831492e1c08df50e561ccc38a87310e6a492c39b90b9046a06647d88d33036a34d438a87311bea1cd439b83811d3e3aba69ad01d183234d41598db51fa600d463b90fc9d5f1ccc11a872b033240741ac8c191d5e336432290ab06023a12925c38505e20bbc925527b9e9649ea6fac71521be1cc46fa873707824644903909f06e63f4431f82dd1ba642546d08587040236ec65890eb19c641247c4917c9fa3161c39b82dd0e6e1c5439883c1213e36846dd8fd121d6481c0d481b51f5e34648558ed29f5f427c38a87310e6e0f047d78215043237d486f8fd121d6338c8c88705035206d439982351dc2320c5c6838f191a4164949907919323b148118ec901d631c4034912318793b4e39982350e6e0f045c6838f191a3b4a7e8c7150e6e427c39883c106e605c40b78e971ba5427e2c387150e621cdc1e0909f21d6338c6fa92071fa2464486f90491f12195c31f8e171fed427e39b8df5240e3f4416e87150e620f048c890df02de05c432b87050dda40c484f86ed2062195c1e085931eca385c31f8ff7205e412284fd09f0b0e39e670b8e791f0540be90a8543228612dc81784c10c7e338c2a887b1225a324c8ac86d71ae243cc3048ff49fa31c5439b91910e620f046fa90df1fa2161c32b8e171cae43ac6718cdf1cd2374a72bc733046a1c5439887371fa2161c6fa90df0cae385c1e091910e0a300c1c2909f1cf23e0c72b8c75180232c46b48f789fa31c5439b91910e620f046fa90df0b263f448758ce30e0a41247c48dfb0cae3e0c69286cf081e1c543988737078243ac6718df50e221c348c88705035206d4399823521be0b741c78c8d20b22e345db8c9920f23b4c6438d9921563f8469e850b20fe130c78252938e6e0b745db4fd18b261ccc11a87150e6e1cc41e090df0cae0e3c6468fd10e2a1cc439b838306e24a4a7e8cfd1032e06a47d892551946077494590c922023b347c38ea30db6416a7e8ca73240e1c547e8873102de1cdc0b88f6521be36944468df523221ccc6018927223a47ec9248a790e1a1c1466482dd07822e34646838f15ce2a9c2c986571c2e257411a8ec11da642ac5f38cb11c0e31d472b8bbf19c6061c66f87110d9e456c85b90ad098610f47824bbfa40e39ac38a8fd10e6e46444b98e7b19fa26745118f2f146e3cd45398dab0e66371c7928ddb248649fc79d8f411bea437c70b8dc519f6449c86d89270e1a1cc41e08b19177e4a644888a851e362a2491591191e2a2bac76b8e95207a3d3c7aa9018a533385c2ff8575253234fc7ed91ad18e6384c36786290c4a327468d8d389caf1c1421c8e570a2649ac6374cc98b2637d486f87150e621cdc0b786571c2e1ccc8c884bb0d92300c1c086eb0cc2332485581dd0cee381c7f88f8499931c1425d8733046a43241438cc91f9e3b847158ef50f62306c69e8ecd25171f1c83552078e2a1cdc39883c119e21c5439887370782454c38a87310e6e37d486f83c1240e43ac67191911f12412432b85930f160b747f78f82a40f1c543988737078205c40b79206a533110c3848c92990b152c6424d6d8e1235b27f8c5131f123fc489e4df59bea1bb494c87350e2a1cc439b83c106da0ba472e928b1b76023c65b90831f7e31468188c50a3e33e1c8f88d309beb1ccc94c8735074237f439b52998e6a0e8486f87150e621df40b781710e6e399494592990b0e36ec32b8df50c7e17cc37686df011e18ec81886dd18a2144480090b7193a12fc869906f1ad232826fac7150e621df439a8e6502e205bc39b929921be37d46d2888d133a05a44ae8fd11e4a376c9218a23146e46c473d897319d63cb48578e6b1d322a9c58c83a115f21ccc5398dc724fe3cec6bf87150e621df41c0838702de3fb26bfcae719ee364c7a089111e8e33d48fd924914f233ec89391c5162240648e78aeb22323d4476b8f1503663f9c760922b124e3c6a7f6c7330e6a1cc439b928b05d20e845c6835505fe0be48648fed1afe41041328e0704ce3fa47d88f36a2b733b48ad8fe09fa342c47e88910a23b447467a51258e6e0f040b78171187a0bcc8924c1b994641bc89e84c30a09346e2a585510e853e3e9158f8f18bd464639881692321437e86f87150e6206cc04787371a360f047ee837302e20b7460d50df8e2a1cc486f83c10e6d437e38a8fd10e56437c398808f036632a48a190eb242a2e6c31f873705ba161c905819d171a1bb41c183810e1a3a0465f8c511a3a433c36391db1fea42ac181830b21c249c477e902f192a14546dc9256a417482c3648fbd20992e6e38a8731036643ac0b8816f240d35b62ba86511ad948562889214a1bf1cdc38a8731011e0f047ee8381070a0e0c1c38171036632a40ce8fb11a3632fc5c690de997f0dc494950df8e66326476981dd21be34ee05980b71b313f9e1658fe6a49b2f049298d1c993f327c926514f8d12453c69d4dad9e7633ec6bb511d9c8e3fe2785ccf31c8e3c2a845cf4b211535d678f8c8a9b9b3734917cf4b21b6364c57b524da232392c575903c9e53) (q (ReplayFast.packedGroup 6 0x11746d283c921ce3ab46e790ed092e3eec1518bc11ade372c6eb4cdf9bd639ac4ce8a2312e6222c7918e7b19fa3cbc3968927223a455c6ed9243215e28dc8d88e99150a1cc4702873719be383c5738c0f154e2e7439687310e6e38146f58cdf181e2a9c7078ae71cd62674511897311163c8c73d8cfd1e5e249c88e91571bb6490c8578a3723623a64394864308621bb41e48b1919ee4424793895d15ee450c4b38e8118564a0c885908c973b1ccc5398dc724fe3ce47ef8f41224e2c646e691a124924a0c4ae896699bf1cdc396873517f233da729caf9150a26743988ae7238a394c8d09249250625744b34deb933a288c4b9888b1e4639ec67e8f2f0e5a249c88e91571bb6490c8578e05150a1ca432187311bd61cac4888f1b0e6e303c5538cdf0e5a1cc40d98b9d21b22f441b9805105921ca484c8e8b17fa1ca47da8bf922112ff63998e31223e351c6a98bfd23e2498474b92791b3637fa66fc73515ee383c573904f0e6629cc6e38dab1e723d0458c8cdf1b4a1ca266fc8a119be46d49418a2b18b63f7c8938dcd238a46847a58cef1e3a37dc78f8e4b162245bc885910d22ea3c5a827c7291f6a44e48844d9b8b0e17645e04deb8e5a1cc40d980511bd6244c6cd812d17f23c9a6f5ce050e6237ac382904f0e66371c5398e0f15ce1cb4810899d144625cc4458f231cf633f47978927223a455c6ed9243215e2a1478d9231250628ac8a28bc3192e316c7ef8f430e6e303c5539127163237348d08bef19dd303e39883c7181d413e2f986ed0dc644e48274deb8e5a381439a87371bd631143994deb8e5a014439881b31bc237ac1648e3123ca447c9308d471d2e43a409490e4988b0d641b987310dda311439a92751d3931165fc8cf697df222c78d9021133a2fbc78a4e538e6a2be46c98f471ca5457e3988ca322bd44260d99296a4c308dc9304e0f8dd6383a702c7151c093b6e8308eda9c0b1cbc70286dd0dbe1b6c88487290a223c9c8a18c451f323fac3998d171bb938162c38e049db73b6c7d44e058e52190c702872b0e6e1cb439484050e5e150416e86e10e6244247ee81b31dba328c904863b1db641a476f8fb5175a0b3468e91810e6636ec7fa838f1bfa08d48558ecb17ae09a48e54fa99f5231ca702c6db0e6e1ca48848f272286494c70286430e5a0d6416e873122123ab473491af1e4e06540cd91430dba1b7c37086db0e5e1ca467b8b8d1fba06cc1b88ca320ce0e3c11a8c99237244cc7658c2aa3731cd463991b918ba388c7878c549c0b442436e86df0db61cb43988f2722863f74050809d1c0a3a7c9004d1188623444776500f8e6a19843758705201d48062c386431fae4804929920323b6487274fc5871d3e494c90e4d0f9e2a3b5c7cf4e118e52174468e8e111a1d4976382925d209138fe5428dc71c7d3bb62b08eeca17333ec89351938336464a7ddc7290a823eec8c58fc718e535f639484271af9337e39484050a823f1c8838ca322fd3e7e7a88f9e99f7371c67d4cd99b8e3cea900c7350d5e480281dc73515ee30c481d522d8d7e37649164c8f86e2323a948ccf70e6d32ee2c98fc49b1f244444587291b1e32ea7c0cf8f1e29306615f8c1899ff42d467f50d197f22e4c80f524b97f2460a784c7150e623c245fcd13917f13c2639b918506e6374c3e385931e11407e39b8373203d4706394928d238247ca710cb091616388491b833b01c2492a8aac3c122a949de0d9809d24ed455616e91549acb3c947954dd9916e22d471e84ab1bb1407e74b8dd29d9742ac69e860d1d95327e64f901f2249327e5739127238a3d046bb8c9f182245ba671c46119c5306615382a499c7117c68f4df5950a29e47af8df4a497038c3a0528b88c647a289ecdc51aed37a694688b698c7318c53c4df5951237d2759cae71d6544968938ae71e7644647a18dcca22f2b9c5428f5f1e7a2a248938f411aee445c6e64e5395ce364c7294d8d8aca1b246c64b8f84620f1c5c74cbb9c7a33fa88dcd93223537365738aeb1d2a40f47258f1f1b9a37da882c0791bce0b048828cbb01ba48da6ecc4ad1bb13ace79d8f4319ae31226d6cdc71b592ffe8938c9b1ffa493c78e8b1117fe37da92ad25518e1475e3839186976331b48d28bb09b3f33cc6cf8cf49c0f3c6c6cf928097e33c8c6cf8bf0a06740cc53c4c4995f21cd45738d931edd3afe0348e6ea11b28dc51191b124924232729caeb1622473c7908e53203b3c7c6fb5033a506492292ac1eb218d327e7a5908b1e3a2c245858c8b067e327c78f51eb832e47aa8cbc73102ca465a846ca2b192e3d7c6bb4cb7951233ec6faccd71e863dba86fd0df05ba1cda6b6c5ed1ad9437e38a873121be0f0439b50dfa1be1c546fa872b0e62023c65b87370e561cc40cc908d20a60d647568bdd17ce49548198cb09a37321c68d50df8b0e437c16e8736a1bf1c5439890df07821cda86fc7150e6237d486f901d012e1ccc11a872b03320e3c75f81dd189140766fa87150e62437c1c1837f21d61ccc11a872b0332407462481dd1c0e448c76791d7027a02c47594c49a03a1ccc11a8c490e55437e38a873121be37d43958199224a37a286fc7151bea1cc439990df227a195c651928b2496437c38a87310cae385c6fa872b033242348cc838321d6338c60c8d64a5174a2c04b8733046a1cac0cc838f21a2) (ReplayFast.packedGroup 6 0x39b46ae8c9d025235e2744c73706b21cc43978df50e0e1cb4744873524d6320492e84c1192601ec2208bcd21ee35546938d211f4a39047d5829d05363e847d6526b9bea301439787370e621cb40d980a50e524174744873524d60d6468e8d9d0b0e301468e87350aea1cb43988eb90ca2387c61085cd1c1a2f2c7d28f65053a3f5264fc73319f629cc6028e6b146e2674511888b1e4633f47978f351b56336457387310e5236b464f8dc51ea2430c6344d9d9b3a2ebc2c98e551bc63e942618d44975f196c2ba8baf18421244919526b980a15d4383872f0e5210b421d851324d6141c64e86432206161c3288639179a3c1476f8599184148762c3921c9c23110c383865b0e5e1ca432185ff0b0e11746d88e111fca31842d94df59bea1cac39880a50e6e402460287330462161c39486431b8e2a145398e6b146e2674511888b1e46244c67a91571e563cbc79a8dab1e721cbc75c872d124e06cc810905d1e36355c62f895d033647445d092431e0249fc9248fdf14f238fc5448c9b1fae05940b38dd51eca306475390c50e813f5e4ae902116321cdc4ce873112e639ec9158f151dae3d3c6e08dcd0dd63f5c929907b2115431664c90c49beb1cc4052873304620b1439486431d7237d40b381650ef61cb439b8f65191e3dc460c8dd318ca0aac1b38e8f06da1cd47348c050b0e01e439787290a8210146de845d0cae439c7c1849b090632040688fa3008a46da747ce8f17c6326480b90c5873a431262fccf512ba259a6fac7331b8e2a146028a73133a222c7918df5122233d48ab8d4b248649fc7ef8e6b146e288c4b9872f1cf633f47978f351b563ce43948541080a1cc439689271e361cdc58c80a50c8606cc2c38d5712ba259c941924914f238fc5448c9b1f022b9c6e68c491b823d3c76b8f1524562e5c944902522ea38cc92f8f6f18be2bdc45090ed08ba2eb27c0c6c9242e38aa6fac7370e5a3a2457b873516321ccc6e38a85180a29cc4ce888b1e46249c88e91571a96490c93f8fdf144628dc8d88e6b12e61cbc73d8cfd1e5e3cd46d58f390e52150420287310c86383c5738f4312ba259c9418a2b249229e46fa8e3f15122c245858dcd0d7a1afc19e8dc11b6238f47a788a11dae3c4c7c04c0597f23014397920d0e56356c602872f241a1cac6628f9b1d713c266718e9c9f371cc439b872d21b249dc1b98bcb1d2e374a906c7150e6e1cb41b987311d7248340b8816f1d2e3e6a906c7310e5a0dcc602872f0dda0d6493a920d1d3a1cd2906c3c924193e6e1ac8f9a980b1cdc60287150e6130165fc8c051e121cb475c90d9179649dc80f4c058e663014718905f8e2a1cc2718c2c91c621ca43218eb90ef605940b3900b223e3a5c82f8ccc980b1ccc3948c050c861cbc75c872d0e2a1cc486c8c9d179638e438290690e5a1c5439890d1180a369439450d1a4ee4342834c72b080a41a493b8bf9203d41a6394845d20d211fc24385049c7338c488f872d00a20dcc0d98e391b2a0b2439a81f1177a0dcc39a82d503e23aec0d982c91d1638c488f80510c860d647bb8da324c23d8474b8e59222637fc1dc8bf2977b1cac2c38da524ee444c5de8e971752431c8238d411781417e22e905ea1d32a146e38fde999b33348744c058e2a301282fceb90ef63334397872900f20134068905f093641a2602c731230a1cb26f7c36d1eca37bc6029172a4cf3c5476b91baa3bf40848ef51bb950a46ea6f5cf511b8e335a65bcf39196d3ae638a8eb89c0b1cd485a8e3d0d9e36a2845ce8915ee422a8d9c079075646ca89ad1351f893ae675c872ea41b0b547dc508ba49e2fe48454eb99d721ca439685ff241a328c5fc8fdca41b45845fc920c9e131ca4784872c9d733ae47028b190e6e1c4438687c717f237ac3989267036222845c985871cd628dc54287290c862674511888b1e461cb449390f9211e447455392972286455c8c48f2b0c9e3cbc79a8f450e5624447da91c11e361ccc53991b51b8e36ac8e88f39248649fc7ef8ef915ee35dc7078ae69df31ca439584050e5a421c8768bad096e3be47504f458e6e43e439485870c861cc40d8929723120b34821809d01423a3484791431baa01e482a8f75223e2fac7a287331886481621892049d732fe46f5872d0e6e1cd416a83ab0e62458c8218eb91ece447c17b90a89e8b066c0ca818920aa2e345f48f44a20b06c4882510b8e524a3483484012215499e3948da51bd61cdc87c872c972737ac3988b9324ce2fe439b872d1efa49dc80f52678e521cac398845d198a439c399849b00f20b2439b8e3103621cb47be8051223e03425c9cb931bd5442e3949069080e442c719842d02a6499c68a4b9397f23ee45c9873705be46fa5ffd12719362ffc6188dcc99bf1ca432187331982426c5ee4deb933a288c4b9888b1e4639ec67e8f2f1c0a2a1439887290e5a249c88e91571bb6490c8578deb146e39ac8d88e9919be1cac4888f1b0e6e3eec707904f16321ccc5398dc724fe3f7c6078aa71b4a44944508a89236a40ca7ddc72d0e6238144ce888b1e46249c88e91571bb6490c6f58cdf12223c6c39b872b1cd6288c4b98e7b19fa3cbc8578a3723623a6454287290e6a2be46c98fbb1142303c8da8aa7250628ac9248c971ebe2c645ff91a11f6a2fe48844fbb86da0b54395870d0e5210142a085870c86))) (q (ReplayFast.packedGroup 6 0x301c53d517d8e563c247da4cbba1ea383c39750f58e5a1cbc6fa86ed0e5210c4324873521ea1cb467b8734a1eb1cac16a90ed21ea40c465d917c9beb3ae43978df5180a161c394864324be19446f68b9f0e062f347298ae71a3e34ac58c87370e1a1c442ba8da511422a9c5398733133a1cc47358a3711163c8c3968927223a25748ab91ed1e66490c79a927f1b5633647a08cff1b9a33fc5398c051cd628dc4458f230e5a249c88e91570e5237d492f87371b4a25744ce8f331e6a36ac39991ed248649fc66c89670e6217fc32886430b0e06cc8968b9f0e063ae46f68bcd1a3e34847d5872f1ca62b9c6958b190e1a1c444508aa7204233dc57b8dad0e5a06cc2ba86510b0e04b40988cab1c1632748058ccf239234ba6d6c9131e3630249248a7919f636b45ff926d1f3e42d47864dcd8e5624442028d83216a33e4780924914f233ec8938dcd1f3e3b5c7889085246a305c7068e691f4d33fe6fa8aa70e5e30142c387290c86497c3288ded173e1c0c5e68e5315ce29cc7358a3711163c8c3968927223a455c39b8da512ba26747998f351b561ccc8f6924324fe33647a089671a3e34ac58c870d0e2222843988973250639ec9248a7919f6449c6e68f9f1dae3c5467f872f1cf62674602873314e61ca46fa925f0e6e3694396895d11163c8c493911d12ce4a0c9248a79154e161c32186511bda2e7c3818bcd1ca61cc458c8ae71cd628dc8ab8f331e6a36ac8f6924324fe33647a08cfb224e37347cf8ed71e2a25cc68f8d2b0e1a1c442ba88a1204233dc9158af71e26327c6098e0499ff1cac48884051b0633fa92fc7370e66371c5428a73180a39ac51b899d1446222c791873112ba35947978f351b563ce479287291bea36944508aa70e5e1cb4493911d23da259c921927f21d2449c64d8b1924be2c643998c0514e626744458f230e623ae48b0895d1e4a1cb4493911d23da490c93f90e912ce371c5428e6b146e288c6b28f2f1e6a36ac79c816702ca1dec5cf87291bea36944508aa70e5e40847218af717fe46849248c091e2622dc45a90c31c1e128c573913ca4bf1cac4888f1b1c4a37348d092491e02302467c9289204a497a712c72b0a8210142c386430dd61b2425d8e2518763562721c3ab00f230947218bb0a2c31cdc6fa8aa70e5e2e7c7078ae70e66371c5428a73180a39ac51b899d144639ec4458f2312e633f47978f351b563ce47a087310e5a249c88e91571a96490c93f90e9224e2c646e691a124924a0c4ae8966973f37d43948b9f180a17fc8b084611946161c32186511bda2c6439b87110e6a2a9c5398733133a1cc47358a370e5e3ae44458f230e5a249c0d9836d20ba44744ae912d22ae47b4799896724863cd493f8dab19b231240b28167184a45748438c6d196a31ec6dd812b24d21cac2588405178234a47e4921320c210b49424c49a5061c1c9248a7919f6449c64d8c491ca71bac7b18d20973f1cdc75c8731180a1ca46fa9163173e1cbc396888b1e46249c88e8aa720c61ccc539899d1e46455c6a5924324fe43a46e38a851cd628dc5118f2b1e5e3cd46d58f39224e326c72951638e5a1cd40b28167184a458c6364b9f8e66371c5428a73180a39ac51b899d1446222c791872d124e44748ab8f2b1e5e3cd46d58f3915f21cd43948df51b4a228455389731a96490c93f90e9224e326c5cf8733180a29cc4ce872d11163c8c493911d22ae352c921927f21d2371c5428e6b146e288c7958f2f1e6a36ac79c8df5154e449c64d85870e52190c39785411632312437586c90976487490b8e28973f1cac4898b9f2042497c78b8ce51dae492473991bb249e2c6493d4df58e6e37d489a87350aea1c0c39787291d121cac2a087311d72355c0b281671eca357425b8dd31cd2311c625916b242535766fa8731014a301475c8d5702ca059c7b286510e5a3a2489a87350e5606cc2ba872f0e5215042028dd31cd235742c385cd1db634742ce842d1ad6441c64a4edb8e521cbc744872b0a82101439787290c8618e476d4d57963229cc6028e6b146e2674511888b1e463a244888cf522ae3cac7978f351b561ccc89a87350e5625748f6924324fe33644b389271e362bdc397872912e64a0c73d924914f233ec6ab8c0d182240948318dc524562b9c78a8f431dae37ac7b74d579d1244d439a872b0e5a1cbc39881b30e52150420280a51bea161c6ab86c70d96301439787290a8210143218bcd1afa18e47088d1f1f8e439c3888d2b1c3e359c7068c94a26b301474487370e5a1cc40d98df5226a15d439787290e56150420282d521da32ec85e8d57096e14449098e2709e213b42778e611bc21964368918c9aaf1cbc39486430c723b6a89ac7370e623ae439691351d121ccc39b872d0e6206cc0528d5706da249c58c872f0e521cac2a08e370e56190c2c38f809c6f374c8768f670b26190c5e08e37053e0a6c8c58e2d21563a6c25b90f51c4e34f46914e9b980a3a2439587291782175c6fa8a73133a222c791891119ea455c4ae91ed248649fc399872f12ce4a0c9248a7919f639ec4b98e6b146e288c7958f2f1e6a36ac2a08405249a384468e8e3d1d363eac4508c7f1d66489c81c8f52a26b05940b38c251eca44d2744c7311d723a240b381650ef602946fa872d18ca1cdc7b28def0ca21cd42ba8359184e38646e98fa51a8a) (q (ReplayFast.packedGroup 6 0x3ee482a514f8d1a453a6aacd550e69457e231915ea42b48543974b8d971a1cda785cf0b124e3c4c7728ba10e593cb679691d89e673ccc8ec4ba19742391c67c4fb39f661ca2602ce750e593b666fa872d17f239d439a4fb387f23eca785cf0b0e5930b60508c2c9ceb1cdc1b682d51cb934b6696872ca3fb25cc73d91fc9b1710b4289843b1b1639d42508ed89beb1c543978df5180a14443948ea50e5e3ae43988df502d21cb439b8c051ee21df45e084c10e12324c22082dd06b233dc7f78d5497831cc439b872d1d7237d43be8cf70e693a963958541096e1b6c7134d55979a3552602cc051d4a34746fa873705ba3dc475c87310efa1ca42c3865120aa1cac5e08dbb0e5a479c8ed8d7b0e69415632885871a3a1cdc1ac8ead1cd21734396857519ee1cd2752c72f1d4a1cac6fa8729085a144c36d8cb29d4b1ca475c872f1bea1cc43be81691ee205bc0b88ea50e6e0b7482a85930ca2190c38391891f821b6c651925b24a5477e396892723bd3dc639b8f711bea301439787291806337c39591fb1f6e3ed28fdccdf1222222c6fa8c051ee21cac3948eb90e6205a439785410c86249c78d872d133a3c8c4ae8f251bb6490c7358a37144635947978f3523623a6467a91fb192e28ac9248f5f1c4a2b9c7a1909b1b8e161c58c86db24a60e141c38383150a39ec4b9877d14e629e465f8a891c7e2a9c6d2911911422bac74a903d245e40648658d9320ea2c347c792671eb1432e57b90cb15fa476c586924d181a37127dbd12f24d1337e6fa8f710dc21b6c36f86dd1d720e141c383830e6205a40b781710efa1cbc3948b1919be1ca475c872f0e6237d437086db0dbe1b741c28387070605bc3be8fb720c6363489882871f863bfc90091430e5a36bc5f2911ea0c72a146028e6b146e2674511888b1e461cc475c8df512ba35947978f350e5e05a47928ddb248646c474c87290dc23edc6e38f3920c63dc46188b190db61b7c36e83851cf625cc0b781710efa29cc93f90e9239e2bdc9008541122640a49248a791c7e326c7a391a11d4a1cc28d0caa71b4a4684450924f16220d6480c8fef2076361c5768e3d19b646ea66fcae720aa0d6475285931d5a3fbc5538da519be228487a8f570862386c8a390a321560774127919d1f2632c48668c751dd23b8c61b84c3229a3c127abcaf7150a30147358a37133a288c4458f230e623ae46fa895d1aca3cbc79a872f02d23c946ed924323623a646e38f391e821c343888f711cf625cc3be872914e649fc8749127238a3d2c8658913205249248d08aeb15fa40f480c8f57245a2c328a3c541228e4932916d1bb16122c2c9168ed6a1972a146028e6b146e2674511888b1e461cc475c8df512ba35947978f350e5e05a47928ddb248646c474c8dc71e723d0457b8a7324fe43a489391c51e961ca47b886db070e0e0c3be854124a61cb4493911d23f649248d08aeb15fa40f480c8b0d1b8a45bc2eb8073050a432a87ac3590e6243d41b2830f06d2466c0ee824b223e40248c98c9897cb2fa45f290a31b9d473e6fa8eb90e621df47e14f718e6e288c6028a37133a1cbc75c87311bea05a44458f2312ba3c946ed924323623dc44888cf523f628ac9248f5f1cd635947978f351d32325c394872b080a0e140b781710efa389457391cf0c9210c47da9149225e38b42c38d4d24d1473e39a8d9316322be4542873314e629e471f8c9b238a436c5889019239e2bac8d08aa71eca3f143964f718e6e1cd46fa8eb90e621df467b872c997f1cc46fa8eb907061ca43978c0502d21cac0b8816f080a15043be86430e5a32fc4938b191c4a2b9c2c3899d11163c8c4ae8f251bb6490c93f90e9150a39ac51b8a231aca3cbc79a91b11d32371c79c891119ea47ec9248a791c7e326c5448385070e39ec4b98f65014a0b147b8913705563f147558af7231647149178d8f24ba36c26c7c8a11b1e3c5476b8f4f1b822bac81e8afd20322c3491b8e21008a36fa61fd0f506d232627e1ccf70e5937d65fc8df497630eac03c804b176143d618c83171dfd37d63978df50dda1ca4218864921ea1cac2028fb50a8244bc7e18cb3187e34742c3922124d143d66fa90f50bde1cbc39491d722ce1cdc3968e030b2645ec398872f0dda1ca42188649180a06cc052905d189e3bdc7408e2d23fe476c8038c231a21459e8b3913b08c243da688cd1119cd43d63978df50e521cc475c90f5221630147358a37133a288c4458f230e5a249c88e91571e563cbc79a87311d7243d44ae91ed248646c474c896702ce05943bd872f1bea1ca42188649204245f439b8b19197633dc57b908d0e6e1ca40528c271c3241747468e6d23c62e42846caa71b4a161c45087110e1a42346048f1b1e26244c45b88b5080a15046c1914aa11b2b9c5118c05146e46c439787291bea10c44ce8731111628ac924908d1e62445c5848b0b251a29ec35f8dd91dae3c44489854123a5442e3958fb5225e1cdc8b1909d24d132ee8be8e0f0e5d45f63988eb921ea458c39b50f58e6e1cbc6fa86ed0e5243d48be8cbb06b21cb48108ae721ea1cc46028e6b146e2674511888b1e46249c88e91571e563cbc79a8d4b248646c474c872f1cf625cc5428df50dda1ca432485f31e123a7458c8cf71f6a1c44386927515ee244c8858bdd1e3633049188dc7250628ac9248f31196e) (ReplayFast.packedGroup 6 0x440c3968fef1cca492c39b8ed918062f3469b8d549ae744e4394872f24963b646b990550e5644bc7da8ce324d215cc6504fb58e5e35cc82a8fb50e554156376924b1db21ca482a8f6b0b263c248f44d738e6e492c6fa87291ae6164c0fe81ff03f632c48f491090e5935ce39b8d731be933c63998cf10e5e44e46608fb31da13dae92587371db237d47b58bb299831cdc3958df506be492c39985ef0dda3b6438187290e2a19043288cc122f22f7493a9186a2f33b6492587030e6e37d4681917903fe07ec6c890faa0ab3b64925870320a933c639b8df507821cb4678873707821ca439787330862492c76c8df50aea457c2a0835705ba3fbc32085ed0ca235b42c385cd242a30ba8afd15f0e6e1cb41e08733249637d4394872b185a19042f6865121222f748a981db21f632c488450918e6e37d41af83c124961ca484891a91d5a164c94591f6a2bf05a439b83c10e521ccc9258df50c8217b48af865121f6454a8e2d1c521b63c8291ecdc7150a48f487491271936488c80e4d09946e3a0c6844ffda24e2a2488c8f291ff93d1e7a38c3e9da31ccc3768ed91d3a3b4468f524ba49637d439b8d5303f23b6482f8da505921cb486c837324ee014464e8f9d0e0a3aa47ad8e8d22f641946ee833d1d79369639687291aa646146d2505fa0be1cac39487330c82426a6bacf291ae9354e6a9924b8e2a1cc26a9cd531db237d439b924b1f222e3c3948d2b19c649f457b8aa70e5e383c573920514e62a146e3888b1e462574792905f122233d48f68715133a3ccc71d8f412486228473d872b0b0e249c78d8f0b234e315c87486430e1a4624893864f0caa47148e0922f1e4134ae5fc8d530e5e3b646fa873724963e445c78e9d0dce34ac93e8af7154e383c573920514e62a146e3888b1e462574792905f122233d48f68715133a3ccc71d8f412486228473d8a370e561ca44938f1b1e16469c7418c571c6a43a48938711238a493c91791191e3a2a246fb8c631e3e3dec788527d9bea1cb45fc8e749f231ca47c88da49c6b354c39b8ed91bea2e5c944902522ea38d4719927d1e8e43a461fcf1d224e30fc6fb4f91a49637d45c78736a40b354c3978ed90e52417c39586ed1e12481280eca89223240727d9c7290c823eca80ecbf9249d3ff67fe8f219e7a3c8480e4d75a49e35d46c98af6a497417c39987290e56190484d505f9bea417c925872ca0bf417c6a98bf90e5e39ec7c887331b8e29cc39b8df506be222c791895d1e4a2a1476c87290e2a2e3c321899d1c1e161c388870d154e2b9c748927519c63dac8c481ff0c9e40b457b872d124e412c88e89731bb63ccc7e592431c76469c7a08c5721d2449c92791c522323d2c5448f1d18c6322c78a8f1f23be3cf48e089129d231ca46a98df50e6e3e443998b8f1b4a22843978ed917f2383c5738aa70e1a1c4438a899d1cf6371c539835f11163c8c4ae8f25150a3a747488af70e5a249c810904b223a25cc6ed8f331f96490c71d91a71e82315c8749127249e471488c8f4b15123c746318c8b1e2a3c7c9158f3d1bd23c4a7bdcf7b1e7940b66fa8731205a078c39b835f1db20c3c6f291a51efd3a4639b8ed91bea0b547488eac9aeb3ff46ba4f918e6e37d41af872f1aa63b6439486ed17f219042f987151d3a3c247c8873122e249d45ee904b0e5941566fa873703fa0d7c2f990550dc5412e39887371bea30b482591cd03f6305488f900b1ee9412e39882e105be447c60a51718e521cbc2189170a49f493c7a58f1d19163c7c79e904b2236406a61fcc3f1e3d35d678e8f3d1ae9354e39b8df50e5a1c5439883c10366354c779816f251d3bce396872f0e2a1cc40d987370782354c16e8df506ae3fbc3948ef30a8244246158e51046a345c7b6919924764a3c8918c7d201e46f436f8db698571ca439b83c122121cbc2a087330c8210c461586db241d36de3978e231b6e3f3a63ec38f046a37d43948c7d07fe43546988d3d21ae3b1a779c7370e5a1c5439883c11db237d4395835f1de646641d082dd1fde414c1c781e30366350c8e38d0d1d9e19848cf51c78e6e1cc46fa82dd078244a2829c7370e5e1cb438a8731078237d4395835f0e521ccc3208431036630b46a1905303f6343465891c701f244247938b95080e3ac409f8bfaa0a71cac39b87310782414a8fbc73705ea0bcc39883c11bea30b48fb4ef38e5e1cac39b8df506be1c5439883c10e520b7477981ff03f632c46fe87330c8210c43768e009de71cdc38a87310782414c3954fcf9f9e31cc2168ef2a41f1cbc39984310be6483a61fd1c51e7948163948541080a48127bfc7370e6237d47bf8c3f223e4022700c7331d5a17cc7004c3f8e6e3b641b28c3ea237446c57350bb994e42ea832c1b30142419490851efa3de3c026a9c73102e202746a94ecf9bea0d8c76c80f91d9e396c8504f0b9116249c88e87291e16487c8f74fb388c23eca684ce6b1d313ce651b92291e7143fe87f90269da31ca43998641086217d47688d090e5215042188c41096e14442814c418e52190422f8c41222148968d3922498c728dc6314f399cd648f28f0cdc723c1481690287289fcf06fc1d28fe6a23b3c8c88e872ca0972c4c8254f2196223c8279ecb1120953c7658c8f1c9b5736ac79e4e999d323ce28f0d1e11e7541568bd8eaa9f1b3eac33a8f8c9f73)))) (q (q (ReplayFast.packedGroup 6 0x409c91187370bae174c75a922b1d6a17549408f1b114239c4446925d0a96362c70f522ba4563c5476b8f5119ae471471991f30a962e927eacbaf1a4a30847068bcb1faa3d927c6ce091f19343e7358a23146e42c47fc8fcb234e409c9118aa71c0e449c9158d0f1ae9403639b808f036640341b98f9d0e56400c2c38d010ca21cdc86c8c9d06e617fc0d987150aea0f2487590151ba62f2c7a48ccb040a3a5c69c91ad234a01a4246828720d63662801c73520060f241648d8523aa085403a8eeb24a9340639b87151a020f2483e4d018e2a1cdc0478d011efa3da46fc83c9225539be73790a51cbd3df6488872b0e6e340449392871c0e367c38a87371a023df49438aa71bf2023c86f8c8d1d3229cc8b187151e9244e480a5163811e1cdc8b183c920853a667358a37124e257485d899d14463cbc79a8a851b8e329c8f6924323623a6493f90e9224e326c7358a37124e257485d899d1e5e3cd45428dc7194e47b492191b11d321cdc91e870d0b0e39ac51b895d0e6e37546e38a850366267457b8af906da45748448111231e0b546c98d2d1c1e38345d88ae702ca3c1c86d8d472366438478e91430a2e2f646fb8e2718fe3c7c3728f3d1e5244645449223204e47bc49d9025210a13dc68e8db91c2948f691e902723de2e5c8ba8e330e6a458c6c98d472366471428b8e2b15cd38ce39b8e0f1c6645fa7bec0791bf2023c0d9837300a240341648f9d1efa43647758c7101a23a5c0f48cb92346404c0bd80b51a8d340639b87151a020f2483e4d019a021cdc1e489271cf625cc6748715133a288c7979151146e39ac79a89110e561cdc839873505aa437c6e38a85202a3f9c876895d18a2329c5398ddb1c76490c8d8927f21d23992680c73720e61cd41e48e74a0e71cdc38a9073079241f2839c737079224448398af70e2a267486f91510e6e34045c78bf11b3e455c6a59243124e381c3958aa71cd628dc7268f3506ae0adc2c38e0f15ce1c146468e7b12e6371c542808f036640548a1819712ba3f2c8d38d091d063d0462b8a730be61bb490a90310dc6340c81a9275171a3fbc108837119323ce468e893922ea45940a191dd19293ce69158f151e7249c264ac0d31929315e7a08a371d061cdc91e8c57245243a478a912724563cfc8e250738e6e34041e48e749a031cdc38a8d01079241f2680c7370792244485890df0e561c348a88e6b146e249c73d897319d21c544ce8a231e5e3cd47078ae70e6e32346e38a85011e06cc87590152286065c4ae8ca71bb6490c8d88e991a0245447358a37124e39ec4b98ce90e2a26745118f2f1e6a2a146e38737011e06cc4ae8ca71bb6490c8d88e99202a065c8a190eb12221cac86f8e0f15ce3234839836d1fce0b546c98d2d21da374c5c68c5114e649fc67e90e9058a08c48a0820b1e8646ac922909300f634f405c888d19ea49846368fcb2132429c8d380c12512409c45091fd1e32488c7a88e3f1b81429e16a836d0e1a161c707870521322f245e58e0d008a429c7318c7124aa3eac64185d91d3a30e492c8ce71a4a19f4344868d22b2143c27a86551912305a680caf71e9229cc93f8d0121d20ab416282311e8641c48118c590e6e2e6494492371ff247147e592651c7d316662c834306e20d9c1a08c9921262ed405c8f65111a2f2467a8d631f96469c8138e45161649b491b916f1bce1aec5d28d1b1f11316639b820b04120b14156808f036631645e58c6d00d201d4682909698b30ab4118902312ba450c488872b0e6e323449391f918b22f5491b8c7120ee34f405c8e4519063eac446902719ce33d478d917523dd3d260cb914321be1c342c38e0f0e0a1cdc64685f30dda485431f903118a21b8c68187111a3a433c3638f491fea49d4860914921560dc48708fe1190e2fd26e0cdc11ae931463768c50a2a31c5439b90d906e63e7404781b307920b2439b90eb1ba62f2c10282171d2e469403a8eeb22a145fe57391c4a2571cdc746912a9997023c0d98ccb22fe09ac1378d3aa257465c8955287878e4a1a67ecaa7150a371c7358a37144625cc5f88cfd1e5e3cd471d8f410e6e0664488895d1b3e3c946a58fcb2486469c93f902721d2488c7fe5271a1d2449c8e28b091bce49c470e52259cd628dc5538d9f224e3f2c9128d74a4371c1c90d4f479c763d1a62dcc5b2306469a7a3cf411fbe3d1a887c7070bfe2fe4887921aa1ff39ac51b8a23216235947978f350e6e2a9c6cf90fea307367c7e54d01954e28dc5118e6b1b3e46c47e58d012479399639b873506da39747358a231f8a25740cb819d228628dc57c8b8d1b2632647229027234e3f2c67a8d9f111a0a7c05c90929c8b29cc39b923d24462a9c71f829f2126326c69e91c51c8a2b9a628d00118a137d639b83c91bea39948c1872ca1ff43fc8f0d1e1217139967328d7319e21cbc92587371db237d4394835703c61cb473a9103179a1c5468f87110e1a3a747d58e6705be0b8488f8fdd1f4a34345dc8bb504263bba7d2ced924961ca43979103179a347c3288df50e6e0d5c2ba87031f4a3b8c26191c321e2166c2e64e679db2492c394872f22062f3468f86510bfe15d438187371bea3aac7f78e671cbe30746d48e2323ea43846398db70a7a313285ccf41244642e48e24e658e6e37d473291550e59399639b82dd249637d41ab872f0e52) (q (ReplayFast.packedGroup 5 0x1c540cc929120ae3ee4632903f0e6940165fc87330be618fc39b86ed0e0e340c2c38ed50e2a1cac802872b21da393a802c735202a40046898651200a15d47f78d1d1b421732727cbf90e661c546289014a52b1cdc8bb929502ca059c7274dd38e6e0dcc8bb8dd302ca059c74b509d8cae1c14376863f213a48fc690866d22d92fe639b871517f20f2483e4bf98e2a2fe46468f6907921cda7b4c7371ed2023c0d990eb02ce44aa646c737191a2fe40d98715079243ac80a8197232e1cd41b68c251756044416a8f671f8a402c5c68bed17d205fc1d3839b02e63adc7ec904519c238228cbcbf9011e1c5439b83c9232e06cc8758167203e34042ba90df179a161c3288a37202a065c8a187110e561c3451189112162249c4ae8ca7133a05f40ba8f491c1e30847498a7315ce174c2ea8e2d24de1b9488a8ff923da490c93f91b115ee0b540d987370e2a43ac5fc81831a02437c047919702ce407c328836d184a2eac8a78fc520163a745f58be717d23eac8648df11a6146c638a899d124e1cdc4ae8ca7122242c439590df0dca44547fc91ed248646c485d8f2f1cd63cd4646808f1df64a1c6ea8aa71c0e1cdc3728e61222a35848f7902723c244148b7849d190949be2eb91431d3a40049378d1f084a34725fcc7370e2a2fe41e4907c97f31cac5fc90df0e6e340438a83c9180a1cd42ba8bcd202a065c8a187110e1a19441ab81e3221e3da415b8c8d0e0e17fc7468e5d1fde3aac2c38b8d06e2362460e8c9919da39bc74e8cb31c4e347c69e90e108563b0c5fa826d045a3242746c2b70e6e3a3475f8d0297f31cac38a8bf914e644e480a8c511e9243b439a4bf997f233a439a8d930e6e0b541b68af9201a28dc5118c8d12221cac73d89731a02249c0d990df0e2a267487590151fce3d9c8768fc518a225746968ca71bb6490c93f91b121fe161c2ff86eb24363fcc71582ff05fa19c469e8e2d1fea3b3287fcae721fe0ab4118902321262ed47b28bcb23f2353a7fac6451fe933a686f8e0f15ce40346808575124e39ec4b98ce90e2a26745118f2f1cd628dc79a85870ca2371c395870d0e6e323448890b1011e06cc1e4871121d640548a18f4912ba329c6ed924324fe465491185750b0e194438385ff127224ec812908509ee313470f8d1d22ca38345d78c94a4473fe47e591a7204e488c67d8f431a1e0b14118863920e23f54156823120462f34328836d05aa3f9c69690931a7a2ed473b90ef1eca341c68f8c7921322f2473f90f1008a3e327eacaf71faa39ec4b98ce90e2a26745118f2f1cd628dc79a895d194e376c921927f232a437c7078ae71e8642c47fc8fcb234e) (ReplayFast.packedGroup 4 0x376c9218f2d213a22840d9901519e62e940ce90011f96491c8d38e7d232a3d0491b91c5224e3f7c54287330c7e30746895237a46e379c16090b2a13b17cc84e4dbb9b761cdc1e390df17f21ccc376917b20621c5483e50318e562fe439986ed206246142c3863f01321cdc1e387151d3a2fe43998737078e1c548768c5120293a7639a87050c6e3a7470b8e791fee40046324e798b0e18fc73c8e1724ba476c7174e9da1be2fe439987350c6e18e43768e9d2062161c31f80990e6e0f1c38a9015058a400462892411a3a476c6148d250d1619e4706840b1bbe331c7f1517ba2f60b545e24dbb8e6e0f2438a907d011e1cdc86f8bf90e661bb46dd87351d3a45ec5c68af71a062a142f98aa714462b9c4ae8a710e2a26743958911206242c47928d651e5e42bc0d7917718ca374c0c0819d032e400451b8db3219e367c84e8f351d5a47b485f83712486379c923927ea15f2fe439986ed0e5640c44888dbb0e6a340c542895d14461c544ce90b11aca3cbc7928ddb248642bc4b9873721be2fe439986ed1d3a45ec5c68aa715ce39ec5388c5b1b5640547a0819d032e40048678ead1b420dc49238fdf244949fe93f8f469b774a447b3872b0e2a36ec5fc873318a24052681cbf90e6617cc37687370e0e340c047900517f21ccc37685f31daa))) (q (ReplayFast.packedGroup 2 0x4a6c3958caf0a2212e48088c670e1a3d8c7298ffb0d8236026ddd0df17f21ccc37687371b7647ac1e3917b1f1547ae39b83c9011e36ec573895d0e2a47ac83e8910a3d71c5439b91eb1cf6437c5fc87330dda45ec89481ff252a25cc6758e5d06e239a473a8af70e6a2e347ad8a37154e29c44ce90b11e4a) (q (ReplayFast.packedGroup 1 0x1cdc6dd8bf91c1e1cd41e48e7497f336ec86f8bf90e6617cc3768f951eba37cc39b83c90e6e1bb48bd863f0aca383c39a836d1ece161c94892391b86) (ReplayFast.packedGroup 0 0x1cbc86f8df50e2a1cc286fd0df0e2a1cc286fc72d21be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80804000800a000008440000000000000000020008000000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80804000800a000008440000000000000000020008000000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80804000800a000008440000000000000000020008000000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 87, 101, 174, 178, 183, 205, 207, 219, 234, 243, 251] 0x80804000800a000008440000000000000000020008000000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
