import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1298a2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb1d5c2b6)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11c63126e)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd1d9c244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1386694d0)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12be50278)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x110619268)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf05d9256)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb9d6c236)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13a8c4)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10a60d418)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13de744e6)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc9d8c240)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f897)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11562326a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe3dc024e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca15422843) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb5d64234)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139842)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xd55a3246)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b66f280)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x6d05a)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc658523e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12fe5827a)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c440871)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b8c6)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613424)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x101dfc260)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13666527e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11862926c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe65c5388)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xeadce252)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11e635270)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a66d280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x5602c)) (.fork (leaf 0x2022043f879) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd613425843) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc4581300)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12de54278)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11161b268)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x112a23)) (.fork (leaf 0x1021e43a869) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf25dd256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xbcd722e2)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622b41882d)) (.fork (leaf 0x13625c49883) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10c611266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12589a)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142854)) (leaf 0x1ea394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134e6227c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x116e2626c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x128820)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x1f63d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d53a8)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x154878))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12f82e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xc7d8830e)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13e8cc)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2b44e88d)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11462126a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf61cc3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x129e4c276)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10e615428)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b324a)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x122814)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1376674cc)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11a62d26e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe75c738c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14f69728c)) (leaf 0x1f63cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe9dcc252)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd259d338)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1408d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12ce52278)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x110e1a268)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbbd702de)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x10ae0e41a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd9dac248)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13ee76282)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xff5f73ec)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13683c)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe45c124e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeddd4254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb6d66234)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12163b272)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xfcdf225c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x130e5a27a)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023f44087d)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x113e2026a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12789e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1448d8)) (leaf 0x3dc3f8780ef1d43986706e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf55e3258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10de14426)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x136e664ca)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c678cb)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13783e)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14685c)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10c175) (leaf 0x148860))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb4d62234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13ae6e280)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x6704e)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11f80e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13d8ca)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xd219c32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145e84506)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021e434859) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xbdd742e6)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10ce12422)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x121892)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13f84e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11762744c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c691520)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12b826)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb8d6a236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x109e0c416)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd7da8248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x102169) (leaf 0x13d673282)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfe5f525e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x120810)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13365f27c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c5788f)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x114e2226a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe35bf24e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf7de825a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c848)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1348b8)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12681c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2444788b) (leaf 0x151872))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd0d9a244)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0d5a2b2)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11b62f26e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe7dc838e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15069928c)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x1478de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe95cb252)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb255d2b8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x138840)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd1d9c336)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x140850)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x87)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf95eb25a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c651278)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x110619430)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee19c2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf0dda256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba56d236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ae0e264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd95ab248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x13e675282)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14227c4e89b)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x115623444)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe3dc037e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb6565234)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1328b4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13065927a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023e440879)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144858)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14266)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x136e6627e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3946a8c5)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb4561234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11ee36270)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13a66d4d8)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc4d82302)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13d84a)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x145e84286)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xbd5732e4)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdb5af24a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12222408809)) (.fork (leaf 0x19623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x121812)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e624c2)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11762726c)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1288a0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14c69128a)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xeedd63aa)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb8569236)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xea1941a825)) (.fork (leaf 0x16224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x109e0c264)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x124898)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1418d2)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc8589310)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x132e5e27c)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2bc4f88f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114621440)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe2dbe37a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a64d276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x134838)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdd5b3364)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x420740c815)) (.fork (leaf 0x13e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x122894)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x137e6827e)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11ae2e26e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe7dc8250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14fe9828c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea5cd252)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11de34270)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x139e6c280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x4f01e)) (.fork (leaf 0x2022043f87d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12d653278)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2644b893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110e1a432)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x106a0b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbc5712e0)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x102151) (leaf 0x133836)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12581a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13f677282)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4f89b)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1368bc)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe45c1380)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11b806)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x121e3c272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10960b264)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc758730c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13165b27a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023fc4087f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x113e2043e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x1121ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf5de4258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc05792f0)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12964b276)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x10e615266)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdcdb2362)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13766727e)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1378be)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe75c7250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc39867) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb5563234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11fe38270)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106e06262)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f88e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12f65727a)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xee1cc33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x146685286)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf3de0258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b846)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2644a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x15222414809)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1308b0)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13f8ce)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1722dc5a8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x117e2826c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe65c5250)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b8a6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb956b236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee19c1b827)) (.fork (leaf 0x1a228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10a60d264)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd85a9248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13de74282)) (leaf 0x1d239471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfedf625e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120890)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13365f4bc)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e895)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x114e22442)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe35bf37c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf85e925a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13c8c8)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10fe18268)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xd159b244)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13866927e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb155b2b4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11be3026e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x129822)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ce0f98236889b113442744658dfe17dc27b84aa88c70ddc45f837888c31bf4119427d909a09f445e827884fb09f4426442f8be62152123c26f085d045608a857f10a5090e12382430445117e429836306d6020c1c082348893092c224445d904e189222dc1df02f2076a22cc2f505e608d222bc855101623e44034455908a01b40ef80b4865b0cb41f344538a622112228c7750efa2182225c72b0895113e3b5876910c111360f5871908971cbc11b44498492088a223c0e101c608d2221c3db08830adc15a822283d7213c38a81eb0e310b8642886e305c10c961928851085b1b8c3b1442b85060a2411a442999723322159c2b3163910861598b1a88370acc58c441585662c5a206c2b3162909ce1398a36881709cc51a43ff84e628ca1fcc27314610fbe1398a2e851f0a3c51443e9851e289a1f0c28f14490f661478a22879f0a3c51042918522282a1e6c29114110ee61488a0687570a4450243a38522280a1d0c00b13f50dbe16089a286c30b044d0435b8582267a1acc2c113390d3e09b898085730ae44b8434d857225ba15dc2bb12c50b2615d89608527254c164829312890cce1648940864f210c34b4129908204a208bc83d022d010e420804286471dbc428421d843a1a34429431d90a21d7c47a8762862f206c25f85fe861701fc18d80d485e309141d242e18ef61d7216bc84b0b8a23742e142d58a0220d432542d3909a0f0c117827485a3171c2bc85b4857b15642ad886080ab015411142b396220004589402181aa008406d42b1909216d446c85b2853725e44bd8071898201c4427429193fe08f4500428f943a287c093c585024e212a146ca0d1132283a0a8ca390297052c0a888490b36212a139ca2b04a628b2065c9eb13d226f444a89be817f02fc4ea400b801627944ea813900160a7c16089e50196264c4d189b500160b0409b89e50196279c4e589cd137a26fc4d889a105a2264209cc9a7112626a2065c9d51312221c4c5400b85a6032c16089a5053e265c15e8987057225dc09c828d051e0a4414d82730016331c66289068017002c48a427384e6248a14dc2b112590a4614d893a851f0a444a5428d851a256a09cc2b312d1032e160829f026e0ae415d89b91376269c4d489a3132626544c4898312e2258c0658293051e250c4a2893f126604e449840cb92a6253406542d385820a7c09b89cf13a226f44df82cb136a268c4ca82d1930225e4440897a859726fc4de89a7111e26a2164c2c9125e08e449842c9851e24ca160c999047e266a14fc137057a261209bc2c105920a7c149828f12aa255c4a78943128a24fc499813712610b2615d896485830ae44b942bd857a0aec1598966857b0ae44ba42bb92ba000c4af42b992d608ec4b642b3851a0a7c4ac428d85220a344a4429185360a4449c429b85620a6c49542b185620acc6628cc312090ace0058912856309cc490429f851a0a4c4a3428d85220a3449b429185360a44494429b85360a7c6618cc112050a7e0058910853709cc48f4293851a0a3c49a428d85220a34493429185220a4c6608cbf12010a4e005890e852309cc48e428f851a24941478291197a32ec47e42918016242a147c27312310a36146828f197e32f447f428f80162432146c91b04e7210448b400b907a2422004c00911ae002a138c00911aa002a137c00911a6002a136c00911a2002a12ac0091196002a003c009116a002a002c00510e2001a129c00510de001a11fc00510da001a001c00510d6001a000c00110d2000a11ec00110ce000a11dc00110ca000a11cc00110c6000a11bc843107e217211ac841107a216a119c83f10862162111c83d1082215a102c82d0015080e3ef800a83ff1f6c00541fd8f22002a0fdc78f001507ce356800683df1aa400341eb8d4e001a0ebc6a3000d073e350800683771a7c00341b58d3a001a0d8c67d000506be33c8002835b19dc00141ab8b1e001a0d4c589000d069e2c38006834b15b400141a38ad6000a0d0c4eb000d0666274800683131394003418789c6001a0c2c4e1000d060e26f800682ff1374003417389b2001a0b8c4a9000505be252800282bb12840034159893a001a0a3c499000d050e24a8006827b11bc001413b88d6000a09cc469000504de2338002826b001c23280048267001c23180048263001c2308004825f001c22f8004824b001c22e80048243001c22d80048237000c22c80008213000c22b8000820f000c22a8000820b000c22980008207000c22880008203000c227800081ff0024226800a81fb0024225800a81ef0024224800a81e70024223800a81e310b400440cf879e0022061c3cd001102b61938008815708fc0024095847a0012049c2390009024611b8004811f08d4002408d84660012045c205000102261018000810f04f4002408582760012041c139000901f609b800480f304d4002406b82660012034c13100090166097800480ab0414000405382060002028c0950009013e0498004809b0244002404b811e0012024c08b0009010604480048073021c0024035810a0012019c083000900a602a80048047013400240218096001200fc049000900760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0xf8c42a43db87b621522e0c5c11095170e2e1884a8b6f16dc42442c7858e213a2fec0010d0509b613687e08bf71ebc429443f8d922132138c271087d02d605a88448a5b14b4422452f8a5e2112276c23f09d917e638b884e8253049c09445d38002081a2e8c719109d128e00184a284ab09543c945bd8d9a21322ddc76710a116e63af88508b6b1d84428436386c6214a162c2c5109d0b3e167884e8653095419442cd859a213a2c9c2530b2516ce11d805a817302e442245b1816221122d7c0b3108902de05b88448adf1d944284241800a09021b5c36b10a50d9e1b3885286cb0d94429436986d2214a09fc253027d015e001805682af055c4244201847a15ba003c007040116b63ae885084ef09dc42645ab8f66214a2d3c5b31091166e2d688488b2316bc424458f8f6a214a2c6c271107109fe13f884c84eb09d4426458b900e21522bfc80b10a91116401885487bb1eac42943b9901a21521c6c80910a90e1e402885486b70f7442a42bb847612aa004c009088904e61c3838d10bd02761dc809d13e627ac4f48139013a27cc06589e913d627d42a889d513b2270c15d89a7014e26a209cc84501d102762bf835b13aa04e42c5857f013a0aec4e289ab06b2157414d834d059215b4199893d10ea24fa2c5c57f108a26fc4e1809d057504e64de89c302720aea04ec9a7013a26a226ccbd309b22f52127c8510eda13ec18e424d849a093c111458994da173c5374337866e088a21bc009086e11122c3c7390e822182014c029046915b62b6895086b70d6c4ee43f387e6323a2c2c3f3191915fe1ad89de85370a6c4be455d8aba26321e4c19b1136067a1dfc3c9077e217a2b8cb8305162e1224ecabb0c762af2238cbd30e622f5222ecabb0c7e2af2047c263011e09921d0c5db02ce08dc002823486c32bdc0fb8af4869f2b2455d88b315790c1639d8860815f2114058888b015d0b2e117837a84d709ac43982668583214422784ea853f214c10c840506c50a46396872910c10a3e429821507020d9a146c845017221cc05a427b89aa1172139c49d10a904de1828731109d045613d884c822708e423840df8226045442440bf8dd61b9c11940bd81b2221406f40a990a21d8447b875c80170a342b88273051e0ae450d829106c20d3c0058137053e0b044fd89e913fa269c16580bd1352269c4f589e912f225ec054850d108902f64c08995017e269c4f48989017902fe4d18991134226dc4e580bf13c10d3e1a789b10742032c4e343618742032c1b089cb13c6002c4fe457182a2290a146ca5714aa15c4522828d148d15c615c8a1707d2102c1e6c15114810ae61e6857106b6278c15c8361139915c64fc835b13ba27544fb89eb112e27a21adc2b91392271c16582bb852626b215cc293069e26ca149c35b0ae215fc15c82bb0ada0a4a2bfc29b12fd15c62ae898e8adb253401e894e8ad72c0c0038b048ad32cf40028b3e880f21445a5825116990fde601832118010eee1dd83f710a6317c3e68c608777212462f83bb18c10fde62f83b118c10fce1f98c8b07ee32221f9c853080e322c1f98c88880f101c42a4567995209c4655436f996200246594361869e26dc1b7855d053e264a1a7c3610ace0a6c1a745678aba264214dc97905362114037897a8ac32cc41188b2e8abf214423082330d621d720e6cabb039a2af22aec9890102262a2adc9e913d615942b1823680cb019402d4559909e0aa410682ce8aaf2154405880d0dfa120a2a7c237047e08d22a6c229049a081a0ebc4770b6d06d642981d7036a1eaa1c5c6d5071512e625c85fe87171b6c11b41a7988a0e2c623415d909616fc0d3815d046d152e389884e834f212c27081a70b7d151615182990469150e425866d0b0613822a0cbd317aa0bdc3a1884e85e30f0c17843f387e614fe1fb885284fb21342158235006209f229ec22f06e114ee2d888488a73213418d8537806e09d229ac6ed10a10fde40c83f710a914ce40a88528a630ea41d9885e8a5714cc4224521816a02ec328802b109100fe2238235004e02ea01ec03f007a212a28ec853075e0cd41b140a187020e0c11a409f813e0284111434b86960d241114519909a09ec13f88768a0b205427842518d6a09444264503909e1c64479871a86ef01ac043837689e31c5442744ef8f5a214a275c76310a113a60dc823489cf19443298845061a139603680b089c71cfc3a2823689c316ec42544df844e0e041bd889d06e9124e3bb878110c100fe01f8493109913762b3856910c1118637f8460880f32246458407103a213a26dc6410c7a2182268c3c309a1136639a8733046d09e613c884c89af29cc54441bd957606f455e44d1845e0a02262c71d109d123e411848e895b12b423244c38aea15ba260cc7304da31d2257c173030a151a17bcbd305ee2f52254c66d0ce20362253cba7177512966068255181d127e64a849e89430cf41ed426f84de327a24fc26f193912761f288af07b5126e27784aa893321242e385710b6d125e2e485c2892b17242e68860874f09b41d343d1988a0e1462343a7874e0df41de83d0880f32242038c8a84df32641378c9a892317ec2fc823288db1bec236420588d61894102848f904a2182241c5f70bea08ca237c4f70a5911b637c823288d718bc478862688d3214427a87830ec1119e2dd88ed0b79)) (q (ReplayFast.packedGroup 6 0x15e418bc659062d1cf662287c7188d057e536815f14dd1cee5e9830317a91cd66158c3a8e672a4c54d41ab9096160431681ab0b851cb61f883e68c8b2aec3228abc89c72f4c2718bd48ba306840c385d08e5304441b441a98c5606a43124189898a06242784721845a0dc21bec1ed03ea0df21bfc41306fe0dd238ec17502ee088a2eaca6d0baa29ba1bec37f06f91c6641384d504f606a431540fb8c661c6207ac9eb13d203d407d82348e3708041194693846e112c34987268e3318e4430471797962f7a02ec05d0b651c565ef8bee8e272c7c10d8b208e1f0f0c1d24137826e08d21bec37d10bd1c3631b82368e1716542cc82328e132a6c55746df8c6e18aa36ec4b3057519462c086350c5914fe32886868813102429f421d8dbe1b74430421b843a086c42747078c9e1a1e2cb864a887f0f1c1e1843e8333132425785470332140a2d1c4c90a92151a2d0c5a30b4208ca2dec6870d1e17f20ddc84b0f9e17342df415d887e16f40dd815c86630cc4197822284cb099445c82688b57211425d854908a507be2d581ef09dd1c0e1a1832b067a214c40b838680e301c4422470191060b3219bc8a507490cd619a833689cb21140f184e48df708342e946f3845a174a108c2110ba50d1e1a3834504451b563ca879704651a563ca86950bf90c3e3b7830f109d1b4e5ef8be105ee2f1c5d48bb28da3072c0ca46cf875a0cac17846cd86fe104c1bd46cb908a02e443f85ae8d9330a461c4415983a2fe420a469997ae2fa2339cbaf179118fe5d78bc28c7b2e245cf463b869a2dca318cb5d16e515865ae8b78881b10342b0462795822b5230dcac115b5184e1f78aaa8c1f2a5c55545eb952e2ac21e7c3cf151105460a88a648aef292c532456b82a2297a2b4ca4b14bd159e2a7863f17b1153e203863d1789101e203863b1761101e1ec863117410f661b0856b17150d861a6856916e90d36203834d07b20d845934407880e2d7a1a6c4c1069a189c57644c1895a186c56b44ad887a184c561443d87de183c55643ef87de17ac54c43ef879e15dc54543cf85460fbc53a42a382a20f3c530415187460544526429985461b6437082990a9d0e862ea81650741109e11d84c709590fce4148698825b109c096439d887a0e72153c43d054d05ae21e816a823310f408c4293852619ca164c29313b20b242b389f087470a4c1d184c113b50eee1dd83f28adb15b41f946538776194a35ac56d0ca51abe6218c528d5b310462946ab98863142354cc4118a11a9e6118c348d4b308c61946a397e21082350cbcf17c91a7e5e88be28d3b2f3c5f1469b974e2ef234bcb7f17291a465c08b948d1b2dfc5cb468397022e5a340c3ff16d10ace57082b28cff2b8c159467d95722b3233dcab7159919e655c8ace8cef2a44551400b80162a0233ac00b14fd19ce4ec83a2852719cc14989ae8ce726ac4e2436f99460dba205cca106dd0fa66518ca6879b3284653409d813a29a2199c09d14cd002e04e800b14d50ae61998a4e813b19cc1e6840b07d2027415c8a188ce70ccc5294671866629421b7cca506dd09be64b826e87e7321c1f94653990a0fca2c2cc830b0919066408584877731741dd456d98b60eea2aecc590ad9129662b855c88432ffc210441b97fa106a1fbcbfb094a0fdc60344a5894a304a31fcbc10c7b2eb431dcb9d0c632e1c2b5cb710ad3101c5ad43ff965a0ffa1fccb2b07f10f8659483e08ac32c941ec440786c2101c2b48b230ac22cca2b4c5691681101e2038b4e85672bcc15943ab95e20eaa1accaef06b11036575834c86c3189c206856b15d20d8457c456b8ad62c1a313cad30c372afc309caa90c1f2a542f5ca870aef29c41f7ca5d079f054452443a393de0b220a8c56702a20fbc1e78a1113da0e8a0a8c1511475159e4eb84c19356270214dc93f053510a649e829a86df10a41b78567195d0dbe1b78cb6885310a42608567195913061b78cb48777130463883bb18cd13062608c7a8adb15b463783bb18c915b62608c788abb157463683bb18c515762608c76884310841fb8c0a8843129460b441b88360fdc604441b894a305220ac41507ee301220ac4a518210ffe1ff84150ac22cea20ac56916910ffe2038b5687f30fe41ff856116710ffe2b48b4687f3101c5aa43e187c20fe42b08b3687f315a45a243e1880e2d4a1ecc3d907c2158459a43e18ad22d0a1ecc40716a10ace15983d906c22c021ecc56b161d0eae21083ab06c22bfa1d5c56b16190d6620d835906c22bf21acc56b16150d3620a834d06c22bea1a6c56b16110cce19983ff013a28541f0433382a228fa164c2c907f20f641d58a128593054451e429b86b2157414d834d05920ccc2b6447988f200b4422454198d20f1c63544b18f2e15dc2f5820081672fdc5fa80b317ea0c3c5fb40b38646213a058c845005602cc058826110f61512221c8550832110a02ac837074a055402a430597a62f542a08304895708ec25884aa80b708ec030805a8a9b10641654533800215320ebc8490b96075a261c20d109e087410785330e2d08f611e84c2840f0004107832f040d126e11d849a88cb08ec23242d185a22122300c855102e1e544024065814608ec03d82ad02ee0192027c035009e0b9a1f2c2ed110a0b9a1efc85507ca22c41ef4097847e025a2dfc5bf109517162e2884a87c7) (q (ReplayFast.packedGroup 6 0x2aec55e8ab311662a9a1edc43906960f6a0c2c52f030a14b21dcc855070e23c41dc4337866e0bc41d283c702b902ce059865e8843108432f43e188421a921acc35907c10cce1998a7a8d4f027453e465f8f6a1a9a2ecc7b518610ffe1828bd717d90fe61fc871307fe2daa2ebc3f916cd0fde1fc8b64860b0fdc3db41e985ee213c27185d90bae0c120f2c1e5109207a432f88448aab003c2aa478f83be1c740ed47818f1e214a2b6c56d10a11be63e9832b07491a563c08850865f1be434a4211865e08b4108485784920cfc37d43918db21514370856a834f311462381a7072115de338857689a712d42698464908f21443b684f509d5210e21d838c90831a2438f40d781ba224406b483f90a620540f7483d90360e3241dc82707190d0619f8341044520e640a8854906f1b542c5453f89f6199c2f9853e88372fbc20d4555868e155219dc6e510a905662e585c0828705640a185c486730ce419d8222885b21443b6842c814b028c0528222905f02cc35242a1853a0a8442f482d85461efc26b815f14b100ce01980390335207e422806705191ef65ed874d8f6e2fac1fb42df8f7a311a026c2df177d012e025805103350126024804d033517c62e5874c8bdf17c42f7823281db27ac4f480ec8f1b1e342ae458d903e163238ac71508350a865c182a1170920ae34485fc853b2e1414e8b8290532e0c4628b848d331a6420a42d985b22efa376c6ed0556213a1adc85506b623241f1481d829e212a2b1c0e90ac62112314c62b11d618a237bc4f70966179437b4819954e1274406caaf158909a642289bf04d1202e42885bb11ca16b23aec81b0eb920263ae884e89d306dc274480787ea0f9a402c8530af613ba37bc6f709a60aea323cabb157a1174323886084c70094131413981ca039c09c8446869f2b2c1a78aa7155d200e426824505a520064268115117609e23fec48b0b33166423a811280430c843c180208ff30b24322823687230e4442f47f790a21ba43f8c76d0b711fa605187e881b3214406c85ac848f0c0412347e980f616ca3f2c30910bd1f863da8c2e8fbf12ec11b4379878a0de23eec5090a0e08ca06ac0d51116035a2fdc5f3104e203a174c4b50d1208ca173c2e911760b9a10bc217046901c62fd885280df01bc03847db8ec2000c11a45fb8bf623a42c747d980060bfc11a450b909e1a2440a84c481b31acc2af40b789f6142c06c8845004e0c3405b47d1804e08d2003c0e5000d036627d80e3108900d606c803501a91d6628484608e972db45c78b590c611c06070807701b519962d880490b5d059e42586650e9505965368a6f02ca059c11a455985520834380855880fb065c03e819a8e93049c1ba470781ca039c42f46fb855208b437d40ab815608d2335c66b0e0d1a8e21d8439070d0b1e42983ad053d09a61d184fe84c309844618268858b213c03682c5080a231c163456d8f0614042d6456b84a608da2a0c84f0eb217e21e7c29b14b221143a489bf0ad6212c26b8767079d10a62a0856c816702cc3514415885202cc20a44a58a8212921fbc0b307ed19c614d8670881b1c4c206434d85361c4c017834d16f10f8638983e0895b0a6c01784ad15b50fe638983f88d031c4c340433385360cca15cc29b05710546017829b02a1027614d809c880f00bc389829b080e2f0a1b0c29b0e2600bc1b0463b805e0a6c389863a8c270a6c0178612887b0a6c017843c8a9f00bc389829b0a9d0f66017829b0e260f645cf47c7805e0a6c2b544c1853600bc26047c1805e0a6c2568ad48f7f0a6c01783ce85470a6c01782a287470a6c01783a281970a6c01780ca87df0a6c01783ef156119de00586768d6b150435a43bb8a820eea329c5410ca515762a0855c8d4f10a435346a588521a9220dc0b3083510860598bf308411ede2148c1e8f6b10a461044fd90a213f437f85ac8f6708b417147b182a6055411147af914e0e923d3c84903ae11dc2e587a68f5b052442447ab8dde1bc411945b7909216dc3d3c8e90a751e765c1829917091d763b6875c8f332aec0e58abc858b213c036840505891e4e42a85f3104e11122a8c9eb0aa227a23c8c0df0afa067a3c7c6d50cea08ca3c6cc4f186e30ea2c8c84908ea19642c8478b988a1d84623478983e2026c0ed4451988a311c3de87c308a11e16017829b0546135c1e7858914b51e063b684f90b711df6187856e850f0a14143885e8ef310ac112827e8eeb01b403784f08ee721142d7887d016d11ee23d847302251396422802b061a139233ac853102a1a24277400b853619d43ba8a5908f21dcc00547758666002a23cc15f148910a660c834318350a6e50680df141d00be017829b08f210a2017c849085200bc14d4773857202723b7c4fd099e0aea3b3c589148d1d96117876387860dc23b0c7c70f8a08da3afc22705e60f9227fc9eb01d227a2161c4fd09fe08ca15fc2bf058602d236fc4c90dbd1d7625f84f08eb3237c262449b899e126a1d8c3b110a5155611585d288cf119c42540758142118a02ec07500b9154e2aa855310c11d5e42585c70b0217123a8c84b0b8e160416b474f824e0b5a3a6c5c7046d1d2e2e485be8d0b1a142fe416394da058c53742c99576190c55e42938b12296c2b440cb8526032c1644749885200b414d4747971a1d0e5b08b768bbb29b42ee8a6e8e83) (ReplayFast.packedGroup 6 0x20a43a548e996ee0c2a40cc819037a2b12180c2fd0602217a473cadd075515ae622886f188d0c0e181856a8f67106411184410f65131e53b88b48487090c26348e587d60f9a471c72b0d31237e15b88de8bcb0e8453744b7896e1792263c4410aaa088a185cb8d117507e60fc830a8957131c25548e18ad2135a173c03900a20b9a128c25110a117962f2876e91bf01ec1714397872e311a46ec4d71539236e26b860e8b0b2f4c5ea873b0ad5127e2c2849e8c7b18c4448863c91b32d8c5bb456b8e8a15aa25dc4bb0e8a140a46bcbc711ab2e3445d8bb2915f072c00287f890332a745538819155e22ba469cbc70f79234656c835885db135c54e8aae80bf017c2d940ab85da010405548cf8802217a3a3c041085513063a388ba86730ce43964399898210321cbc397073208d2466c84b0cce1d42465cc4504e6311a436c5c70af6169a434c869109512262448112882b105411141e783ce0c4c436463b8c7615c431e489b8c6218f2347c1e1062609c22f1c5e30bca08ca17dc89b10a503ae422826b051a0254223402f805e153c5df84710d31025e03b80eb05f6025a342c68f0d09231e5c1821d170908062c1820086cf0d9c42948c59092172c23b853a8fb329643ec884a88a71e0c2b74147828e114a3a3cb6f109a2d642b887468fb31f1c3ec48c38916044a45fc73b046a0bfe5e982ff17a91f6626b8767055d1cae5e98bd50e761f64271449b896a126a352c6a50e550cbe344832e83972aec0e58abc917b08fc11b413f823e04fa44dc111060922660f585d1046d20b6425848d0a8520262f2849a8e271a2440446a78db208da320c8510dc61dec2b745678d3200bc17b8ba8882b1104299436b8c82127a1b1c6e30efe211a182c409102a0d8a021c03d00850abe1b5889910590a6e157836b11320c12017c2af11320dac35384150e2600bc14d856717d10f3e44c836b079d1e161b588990f0918f6157863c869b0dac44c86a7069912b644c836b09591a6e157869a894f0abc253415191320542203c2af11320dac35384068c7722641b5863a8c2722641b58612887b22641b5843c8a9f0abc1b588990d4e153a3e3c8990f8d130644c836b09811f0644c836b0f811efe44c836b0f7d0a8e44c82a28197226406544d786d6135a1f7c36b11320fba33bc36b0ced002e1b5800b15222a92137c89b04dd127e44d849e91770abc5d148b786d62a3a45ac36b151922ce1578ba48e1b10241f8838687b318d4386436186d60abc44c83610c7a22941ec48b1837a2a9a139c86f047e1d820d2c1270ec9068e0d181a509dd05f642a827302fa1102457cac71526183a456c81500da213a1b9c86f06e5070e0e1885e8c37186c1ac43198a86227a004c319001122ae267889e914b2db44148b6e913732442128c92869f2ad41a741cb8396071c11a436b950605ec542436786d6226c1b348a38fc230f244fc6b10d6608ca262c44f0989098e1868262913b07c405281da8e3f1db438f46278c4e10323fec4f90d661ff2444c2eb11120bb2162c30d05890e8e3d5884e84d322641d182689133269c4d480a68e530fdc5bd455190a60ebc39441c188560704143454b909e152c47b85f887470e8c065855113a9225e037806d0bf10ba6427854105d2140a133c21b04321d7200fc023003e099a162c84f04320b1244ac853042a0a3c44d836a8ad70bfc39f856a842f085c22c8235014209022a2cb830a8a2e12449c359158a2b62448cb8307222e12447c4a3046d2236154822291170b8c46382e4910f21143b980b9061e1dd23aec75d109d0c16353830505361c4c017856717d90d663538358881b1a9c20643ab8d4e0eaa33fc6a70cfd0ace35382b286c31a9c1b0463b8d4e18ea1ecc6a707b115ae2b58234910b0aa4441c21f0ba52206186884e90ff08bc2a6807906e121c6426878302b90d5e10d83570b1e102443844b18b0612c2020c2ed00820b8a43ec419084a15fa43dc85510361b942c5418183020adc03d805a90f3214c087838306d121de2388bbe8e672b241a7849d0e6521d639d84e300060282438c17907cd21be1c98395046916e6187830d0b721ba44274159909612140ac45df94da177c53746e197061b845c247db872a1f6a288c5110a1e16da436c3ed04e121ae450870e8b8717142e1803d078e09d238dc71b040121a624285cb0b7d1cae395884e90cf001411b466b906a17a433547db87261f6a024c049103d219603380ba90c71d8c1e187df80f20dea395c7df08991a96427872b0d4921862e584730b4d1c6e09387628207040c08385950aea160c38d4115909a09fc43b81148af315e431a85c70b25217642683cb007609d242dc84503be1f9642280e1103d16ae18987e48a57211429588d90b551a9e57381e515c90276353809d0a6a298a04ec09d14f514d65368a6f14b622ac52c42af97362e641578535109d1c6e36a871a90b301b40f18197115a0652110c2210ba51c3e19e870e8fe32114186802b015d1f4e25a82ba8f6f291c2bb884914ee29e40af8a590ad1142e42880bf0fe1073e3a68bdb17ba11c45df863e835b06b4427850b102a073c3ef84f08f6b0abc42786e910a11a9634585408a57211425d85490a5506760ce8883033d197e374865e8cfb2aec0e38abc859f213c1668883059d19e6429865f902a0ee2297c67d0cf2)))) (q (q (ReplayFast.packedGroup 6 0x8941e1811484cb1064250417f8c5a05fc31240ff8bba22f40b140fd80de01b41d182ba801303fc07e83bf001100a6332802904c907860f08270826f1364001813688db11b42fd4945820608ca4a0c75f088d24ae42a86ef125524de3ef8234863f0c7c21b485d84a20ed4015808e8ef3173c16b447f909a0c6c117885c80eb0cac03a44738ef208d2089c47308fe044a1ebc17b07ad23be3a682f717b50f5e1eb84449153229c3c442ef845e0c6c17747d988c221523c2c2690fb10abe3c282af10911fc6429887911722412199c33314da027415c8a47148a22a45374169909621242e7816885230a4442743598fe20d623dfc7bf11dd24b63df89368c37186c428417d82fa2152169c2d31099241649688528fab13ec48247b7878e1f5232ec6ff12810d2615a8348886319742184137826e2f4a149c2930f6d24be00b801302c50b3e21182e482b7049c0ad85c08427213c10982f3059d1b7637f86dc804709fc0118274914322841d248b1875a1eba282c21b041a14144274747909a1d1c117827e8fb31f6447048598412220a41dc25704fd04de5ea873b026d1ce639c8a448797037c42c406380c61fa2103c22d040d09de42683cb007609dc42e40e981d2151a3c9c855106a1bd441d88fb0f25201636a88548f9b205c2c5458f902a22c2229c851106a24ba166c85104a20914229884c83e720140f9858e8553213c154820d059915fe20483f50afd0b8e008800d0882107417143b18f9a0ec22dac3210b69238652c884b109229142c488e08fbf1f7c1b84943877a0f0438342c992320b2431349418bee1dba49fc30f127124f62388baa927708bc431445f90a608d410a845e9273211401380e30b5d24de47788d0926b1e640b1411d846a028408e493397ba1d32498c30f063906160c285f0908f1ba4423492f90a21ba4127475d909e1ba43ae44c5925e08d2148c291098923060c487da8a6701e4055451d90a6044428e4277918209da1efc85508320d1c1ef4349869214ca492ca9b156a1cca0b0c5cf02c2212a484c439108504fe11a84e9027d07260e4885091df09a43388a63098e2a741f788ef06b122c642a88350dd20e1a3f8c43d121116ce4ea84ff0f8d1546429832b014215420b2c84f00b616cc422806f0eda140a0b1ca6d14de059442485891096058c492478983be05b43c44739908a01b40f187f08c370c742dd86b10fb9135e4df884513aa13fc0e6435984d219c453184c70ad2135c39c8a93087a0d64458861a91ff140447f492f844a0dea496c10f07060d92169c31b05a524ae42a88150daa0e1a368c0670da123fe33488fe8f2307043c8458d894e1a72218c7cb0b19079e21881e6838b0c8405441c185060a240e281c0881712f42054929918a112a493c3b7074913ce27989be921f215440a890e907721542f9883a924b058411a483d90aa17a441e49238e9a235c5ed487f810606520e4c783113e02a20e2c1c9038a08d2406c41910fd0de662a855c823b04741bc42df85be311223dc47b0465105e20c87648013105c00446e1901a23420f3c3b303cd0a4e2bb84c70526170a2d4c7cd07491696223828c89df16a42d284ee8db30a24400468d96da213434b868d17062e143708b7b0db20fdc3fc8921958a0eaa48bc269122d247e26a862a923b2e4434d491b975218fa2b3c627093a0732203c4070acd24660e68613093a189a48bc577098d179632287990bc9245609084e291d321345b7857111d10bee40a82fa922713e436a4911880a0db2487c6d5077118be3fc800303950dbe264862e84df09bc1b7490d883a11041f3490b8eda114a484c49d0c350b26164855a920f175c5bd441586961052459c30307c90fb61f688b289bb27ac26e89e888a713d4229435b881220541ad40dd81320372482c0a70fc9102e2f083d90bfd0f361e6840a920712d4278417d883205f42214901819615a245bcb91101122166168c3b189e15741dd83cd110a102a45ac3f500da066a459c3eb0e0d223e6168c3b189e15741dd826f06de221624f84a51892312c1e88c250d91206633981ce8963141c3ee85a10961037603d80dc8e732a4c54d85eb103110365e68bde839b2a4c21e8627116210320e0c1c1037e0a1a0e1cabb157a07340e145e58bca29b233fcc450fb6311a0fec4810b7d07ee39b81fb0e7207f44474103823617d408143f98cfe0fe2159c2b307f11a0633f868087d30acc340426f84de0fa21e6c26f07991a6e459869a90db22cc5dc480991662eda199c333116d027604e88b687572b7c1d545c394f222d20d8c2d70b8506b60d881ac87b70f6c42a452183ca14823e0c86d109119ae280866a8aab00342aa465f8cbe21522acc559109d12de37584b68ee312cc404436386c621420c0c0990301082e105888484230aa4108411781be045a193c231064d01ce030819680bf01cc02f458d8ee21632206c7c108190e5e1cb8c4491ff17843254715958a186a256cbcd0e290d66256835891fb13dc27c823291f3135c2f548f786460c34281432985f20ca23dbc7b7116923ce2c384ec91772e3c45d48ef893a2b123a3c22f0e8d014602882e481df27ac07789e891bf0c6c46f477790a21da43bb85ba8c77156c31d48ed8bb230f2414c09504691a9e5ac884d16de15c444d452d97062e1437086a6828f051c296474b9176) (ReplayFast.packedGroup 6 0x1b5e46e88f88c1f1b5c13644a58b46183a24fc49f18aa129213bc84d045e0c6c13b46ef8dde2054420453590a6028429a431594b2212c31287c70629223621e880e826f04dc6154889837a224a43fca930d0121b62388bbf178d14de42683c30a6d202647f8a931249167e5b0859e85d70b9446482ea8a4f01bc293828c86e30f1c1b848078b2e23323e9c56911b6189c5b6884d1136158c1b0456196c615823dfc44104e112860fb8770881f176461e84a0855b0ab444643eb881e0fac1f340a3810e21fa02fc0a302ee017a3b8c8a703b51d8e3dc82368e9b31143e18c468a5b14b42b8884c866309a43418a4684eb034413a429f90a6088c198810b053d1cce2c4890111b5189652c862481ff03fc46d460f916e183c388c8a516ed1ae65c285710d722132378cba90e222eaa376c84f0de2240a370c32b07860914458431591ba1d9c29f427f909a0a1418a827e89d310f43768264837306e405084e88b870fec467453590a60cac1b3426984d2131c2e185350ad11a6e313816311b51a0647c88930b3a19c60de8368826f1d3409b8bda8cd3131c23c80ca8cc30cfc11587628c9b106411788de8a6f08bc18d85368a97161c2f84537909a093429b8222834315a446d4187830e06842a5464189ee1f4a1b4caa711b50d961b488b906c918ae46e86e08197032c26385c30a6a2402312c3db14c6170c3418a4712010f7e4248a450b12245a0afc53f11ba291c2c4815f1489050633b81408117003410d8505011613c420483de8a8713d42a1415187b60542307cb93101117ae5c9886c8bc32e4c34d45d7972221b2171c5d705c5168e2eb8b7c87ef0fdc171459f87ee2df21d5cac70755167656388d086670ccc54f458f86662a82005c3330015027604e8a9e8aef02745504567813a002a157c2af0bd5157e157860e8a7f0abc54e426984d215da239c2690ce1032e06585768203222431240fd820203f21a3c473109903ce0078346801303cc00443598f7e0d6229dc8350a7d13ce2cb86610c9a192a24dc4f50b4505660ac884a88c3190442844438886214220ec58f10a90c7e0fa831e87df04244954063855a018a1ebc6f109350f3e1a183d685ab275427f83ee856713cc4ea429396b200ea0a0c52f0a760aca01dc03b0292212201dc03b013a0ccc52c82b90282291201dc00b083a0b5434083cf15260b541f48ad100761a040a78292879f2a9c1e78732883b2a7c2978681124a107415c814914890f6e0658670879f053c34182b902922912149c3db10a2212c149866b106a2a8429f83ce87b721540aa815307b50f3e1e78a9d069d0b56472814f02921a0c52282b885270a4c41a885085270b54149814914890b5642885e10c9e032c134880713aa26fc33482d50f0616742cf84610ee2157a01dc8510c560ae404e800b123e159c31582b9013a05540a4884911d200ec0a7884b0d0619ac47286810e662a9c0a983da8077159c0a4884d03b218ac15c809d13aa032c14988e515421a041a78733153a2a9c01d88e0923f2a4c54f852f0d0202745498a9f083a249247fcaa7093a1aba20ec14f0d06052442443db82f210740c0844107b523a62b38855106a0524424864f0c560ae404e88e911fe2754065829311ca2a84340834f153a053c47048e9909a09142b3859708fe212a2b3c62b0572027456883e90ace22a2472c00b154214ba399caa115661cca315c1491489159e553800b0cf614bc24e8a93153d10f63748850878b0f1c1e284e0843b08741524347868e1bca208c41111c90f2e21e856682e705cc0c3862a838f06540e3862c83f30f2c424403b807607e229ec4190a79176e6228c470f8a0e4c5368a6f125e03fc46588490bb6057e0af884a8e9723a43a5830a9177109420c858a8ddb1bb43dac7b510a90fd61fa83e788720cf41f34631861622ec45286309227189c45ec92f0bbe22ba455c66d0b0609ea24dc5f709350aae19e8439055521a60938417867a105a155c17905551d961a0876482b321a44758158912b0f3421d826e8ac727ac4f480ed0ac622421c7c4f712250aae155838e91072dbc42685710d2d219624688aa8f0b209c48f4505841e1414429469181c221922d1c66d0b45189617583e50102109431245a3891a1e0c2d14683909629642c488468a7724944734185830a14ea2e8c1eb0ba217c21d8c3b105e1169e09d813d0b4d13f61de83c110bd110e3c184fc868b1e1430740118022003442a8345088502ae055837a879f275442284ff079d0b8e3418691114a2dea10fc31b00fe08a41714091843e220c04883e48ad309a42b44543909a212c24685430f062254426884b091a19b42d1815c91571e1c2a348959156151a447c4410155211e53184c6900f032c13489d50fef13d44df46878492174a131c6670d0d023e1258262805316bc0478028816b211407480b48b7f0f1c1e2884b0b2e16fa30ac5bf0c2a1702274c89509d119063b686408d5f2acc5644665804602aa2fdc0ef115d15e62c085788adb12042a3454d90a220d43fb40ff8bbe03fa28ec891061513ae428830d109e0c3c37484ea89b3211c428438f8832201a132c26510a90e26375849a827304e41c4838f0e0d1286357888e877f091442682510ad90e8e429820f0a390b16162884e865b0f0c19e854c84e3106419642258036007442682450856)) (q (ReplayFast.packedGroup 6 0x1ba421d8815059e12d421384650bee1bb40f58b59186e2d845bb856317662f1c14d81e5154e188c2c587a50f36309462388e4859f254418c8815109a212c422885110921ff437489650eda040c1748865005e10ec36a889f0466000434485fd0b7a062427882310be20b3c553816d00410b3e4a8884510a21db44b286e9063220544258849020621343fe82330d12062461b86d5113e16f452c8a9316da2b445d48865177e29144de8473013a0cc449288e7153615a42c486810ec60ffc4ea8141122e129c33d802f18aa2f9c21d86c917662f1c14d8b5903c90a6e32187990cfa19fc395895683cb106c2108bbf137a21143e9863f1266253c4af873d0ab60642010c8510eda07c403f814b02a6144444e80a50ade079419080210f4e0c0c1674191977e2db442686991292101a017c951063221344258845005e2194428402f83222a9c5df8951063220544de8473152602741988ad102822494473891712ca2ea42538b6d109a2a6c52c884b108a21445f386e90eda0c7427b84f509f2275436a8149109229142c48103128a15a434086c9113e1a2462a87631766202c2fe85bd186e13c40c4867b07fe2f1c35f86b70a1a143c2f8841b170a27ac251842116b21fe42a7802f0536103a0c8c95106322134425819110890cde36a888c832305b442886e90eda0c7405384f709f2243c0f8843902920cf40a98771109205542208945121a00040c887e904450a6e4ea829a863305244a8885110920eec422876d09ea14ac426878312ce212c246885306561ba433683d7075a0b340a586f906320cda1ddc965175226f42398a93013a0cc44928ad111ce2a6c42588490b12296452285690d021d8c4a88141122e129c5f3885318aa0f446138ba916da2a4c61b896b18aa214c1e88c27175211c434f882f0d52154c5d9840d0836228c626855d0776225446f843906d5237e4298c5507a2309c46f892a92d72efc33d882f0d520ffc20d88a3189a15741dd889506d60fc40bc843904e20ad415b87b087ff27544de88450e2e19dc5e38bb307fe1d2a46fc3f102f209c415a82b70f61154e4ea8b6d152626f42b18b7716b22d821ffc55307950a6e1ff829b01de16122b1cb6d0ac621323c6cc2b11be256c35a83cd0f1a0daa2b1c74b0616158c1e5496981de0f2a4b3c43b10a21e0c26c496590ae01943d8438f863a0e3c32f496387ae227a2fdc9bd0ad22a9c54988db16da21143e986430c8a14b444d82c9859204bc2fd486589a6052442481030a93251444f832e8997132c2a4886492c32a4c2ed878b11b61914313495f985a237c3ff4955985a237a364cb6d137a15a446d86c916ee2d645b046c98e960c2c3138125026a1fe209bc41b08421ef4476894f0d5a0f4435a8c25112a04dc36448f98bb223e2464c6990ffd17962f2895511921d9c157495d96b20d824adcc370d5925163fe89448fff30dc3ff49598ab6157a4a9c10312a5255e3de894e92ab22242f2463d8f7a24cc39d863d0c7d2546427806512a1254e213823292a3215c3d845fb9526189c2fd83ca8bcb2a9c55788930bca1a02198c4730661253e20d84210bb223b435a8c4d0d92225210bc2170469180642a86fd0c01253642a86f5104e210a14ac855104e0a5243dc855104e21ea14ac6e50719090614a824092970dac44a4217844e085a442cb610e221b4c47447ff8d5a22123e8c773103e1f422d6c7ff0ff61e5c3ca82c30b59252639d889088f311e413441a7984a1cd207cc56b01f2069a23dc2c308f5251e2c2871692071b7444a4137986e31346278c45188e1cf461d8395026d0f8634f840d07c2240a47cc6b511f124ae34f840d11d111e623c8846923f2f1c09288d482a3032c23c815091c31ab447048d19856234248bcb5907ed240e354841b0d6a228c47cc26f189a1b22474c82f0836239635488a311c31ad462683cd0d9315741b5429b8a9e2f7414d43ff97b60ffa355c6c9189517662ec86aa91bf176461f47e18fc21aaa468c7e1187d1a865e68be08cf72f2c350467797962f822b3c6770cf514be2b3852e8017002c29746b598fa1ad2329cc7d0ca50dae63e836a900f31fc35a47c398fe194a36ecc7f06d50dce03782ba811720d442a400f801e022a0dcc42506e504ce0dc8852820f048409940fd820e03f221bc3c1086d0f761ee885281ef13dc36e40f3856a03ca004c0f700111bae403884a8c831bac320436586ca214a157c53f055d0fbe08283ee8a7f09a429f44c780ba088a0a8c151098d1476253869e881714745d943dd8d161f141ee41338266102a047c219011d020e0418462886f107c21b45df85be1d3415e87c2815708d411380aa8bbb2d643a140ff81fe189a0b1c5dd0bbe058a369cbbf0da6161c5e54711977e1a8434e8bcb05ee2ea425245878bae1c442f5456593d615944f4455393d627a407785650b0913b62c3855309d91d2e5b18b770e95190e55e86431575219e00e801b0a89049609081250a5904d609981350a591eee00980150a891d8e5ac84a484db09b43dd876282c7219c0b148cf8dbe08da3e1cc45188e0b7c3c587c30aa50dbe31b836e8e1b1c3413847d7824e118a1f9c3f30fad23360bf8236919323e444448b98c622eca334ca630cd112e61ec84b89163214c410868900e1229624e8920897312e411b4841861617aa252cb610949) (q (ReplayFast.packedGroup 6 0x21fc260813b0bae2ea45d9892b0bbe15b43c54161829e212a09ec84f0277019442b87b081df212442a86f5104e10ec422857d024604ec1a180ee8277215441385e70dee1862091c8550bce1f32077c14b124e1642076c1f3062a03b44268845080e0e3c0b040ed862a21543708853102a0f0c12281f3108a21443b686e5052a0ee41c784d30bea0d0c3ca890f11fa1ebc34a813b027a0c941da83b7109220743e080ed154e1834308822f04ee048c0d885cb0d4903b60f98851062a21143b686e110a6215440a86e507721e5414a85f511fa134c4878695027604f4216824507860d0c3d783b5076e21242188363071e20740c285890ae22dbc56889bd08e60ba454984f916b20fa434b809d148a09a449288e70e5224746128c5517ce11c461b80ef09822d842c383e1176a03b43708315108a214c1c7824508fd03b652c80ec830b21244228c45188e11443e286570309101e42a881b0bce0a521efc6b1065d0c5642785fa824721341e18245045e108c42b80650a721d94091853685d3215441385e708890b1e2e485cd0a9505460a8833083e7229c1ef89bd08e60ba4429814f066215dc2978a590c76215431185fb10a21ba40b0881b108a1db425f81eb04ce0cac1d683d1184e07cc426845315a22db45f38c5517522efc61b858906ce0e0c1c285790ab621d416382cd13aa0c541a788e707f2245c253869d11d21c5c3b1892d02922912163c79d0c762154374881b108a1db425f81eb0ab6188c2c489bd08e6053c19885770a5e29641e88c55175230dc0a486f9029629140ac856916b208dc46e83e909360d3c34b89d511ce129c49682c687bf052442442e990aa188c31d85fb10a221140f9876d0dd20524340867083e7229c3708c2510a609141e1831b045e18ec42286230bf621443b688550dd22f9c62a8ba9186e26f42398149109229141ef86810a7615dc5498ad1153624940a088e7080e188c42a86e110a609140a48849020618ec40a83c3108a17ec428876d0dd2053c0a5815503e6249c1a183410476251444f86890b7a13c40c485fd0be21b04288856e83e72154429884902061ba440a876d0ffa0ba422b87950d121ac40c481f30bfa1b0c0ac445790921ff442a88150eda1ba44a2848312a612d4376864103d617c4158857b0f4608dc22b84850c2e18742e2440784ee008c4418a59094e15a42038bbf16de1d8c33d890716b213045b085528d0320544248845097e179c32c857d062e18d444c814b03ad19c60a780208c77213c2fdc85700ca1ec21c7c8510eda2154374838e858f1ca416388848aa71b4c5d988850bf6154a311c14f1095187e42a88350c01154e20d84210aa5186642a88170daa115a2a9c78d0a1e154a2fdcbc70ad61cec3de4573977e0bdc38b45638b0608f2222c8550ac611122b2c67f024225822b1c8fb0719157e3dd81251195157611780228aa7106c21088ed11c210ec47c454f8ae6075a29ac9d5125e25a2286c53f155d13363de893d0a190bbe20c807b05dd12ce26686370c5111be42284b308dd143e1e88c248a1b19cc477440f85ee10320b1c79902c507365498a45154e157c424891303990b1e5df8b610e2212945bb88e906161c5c39d854482c3053c207413f90a60cac163401d803a058409f42af90a60eb429a42a3952629141348a9b10920abc15188930f322a4c340889302c719140b140ef952627540658a9b155e26f428688930b3a00140e580ef0abd14360658a9b137a211455788930b3a190c4ac44f9813a14ba232c9470835103e42986e1004103b64ea80ec880f1624340853b15a10b260e686a681db0b2407643ff8322189a1ddc03109a103b654989bd108a226c076813504a619f431d43ab8c4e15821b0c5f5115503b6549889b10ce1eec2a281cb01d9064652c8191109503b6076836086070bdc181884e86332a4c39d82ff06061a6a164ca93137a15a446d82c910890c0e321867d0e55008601088550872008442a81790022099415b87b0835706ac466429b817e12aa0f2cb6d109a239c3948763116e224c321879c80432544426884508a600820d0c9210ce20eaa0c8c849148a16240d0402f8e962eca010c14906322544426884b108a212408182cf12ca2ea44de847315260274198892515a2239c54d8a59148a15a442588490b121a043b18141122e129c422884d12a20c644288865177e19ec40a87fd0dd21db408182e9005e31545f3843b16da27541ff841b0842008425a842708ca07ac5ac85f116c22ddc2b18bb3178e064430c861f02960b5a0c8c5fb0c7e24cc61b819111da190c33e88e30ffd008601781e50ff605e452c8a9316da2544568896517522114425884d063221444248865177e29144de8473013a0cc449288e7153615a42c486810ec60ffc0a08917094e19ec5f3841b0842275440a87fd0dd21db408182e918aa10ec44f823300021a242fe85bd186e062427882310be2008455386c917662f1c5ac85fb032218fc321867d12661cac14d42cf90a21ba44b1890a853723b44644191954e30dc5df8a93137a21142fd863f126623b43ff869903222f4c2b280ef0605079652c8a9316da2544568896517522114425884d063221444248865177e29144de8473013a0cc449288e7153615a42c486810ec60ffc0a08917094e19ec5f3841b084227540178c550eda) (ReplayFast.packedGroup 6 0x19fc25e872f03be23dc49c446990a20cc431289bf13aa1db423440579096009c144803101c6015c25487788a1721443fe88fd0a1503be42786e301dd17964ea84ff0c25176e1bc8c370e69175e42a84390bae05e442a45d784ca004415b87b0840f092410345bf8e920b5a0f4c84b0e761cac27181e9002a121416b85bf024e01d210fc6c7043d119623281250af1157e5d484a50e86156e5d4884f0e2e19dc48f84e28a1b24041b440dd8e2e037217bcbbf0e520bdc3a182e9184a214c2ad855f0bad0dbe4ea862514b2212c2d9836e81bb106c06bc853184e0f442f740818636026c2f3814f109615ac33f80e3006218dc25480dd01ae0d0404085e50c510dbe286876705d906961b781a50dbd12860a7884b0ca2077c250447f905e1c5c20d85ef0ada176c3de88db08fd0dc6093837085970f0c1654653878608bc08a463d8c561d0a31dc153111d18d6425866d0ea1119616a8bbf0af217bc3dd84648c6315e45b68742892f212c33184968af32efc42083250bde106c2b986771752235a1c2c3850af221d2311c9bf07fd18465df82f711a5183e3128a5910962124522858912020bb2306c7170bf7106c2f7c82f086108fe42888550bce08fa2f6c40d10da1a822c8c41b0e7616422f5c075184908fe25b88550dd2205c21d86a30c021e5c0e441b9847e0dbc09381b88ab72efc2c684a50ab5179623581a5884a06922f1c44304661c2c46145d990aa209c09141c985860722216c5d9085911fe313847e8863228c3f084308baf0bdc5df88410ae6106c21088d50bad0c66252830b105e1aa41b1831907991786252830b105e1aa41b1826f06330dac2148319114504d63b686e9063903fe433813509c203fa2adc82f0ab517562ea879d117e248a2adc6a90ae60d8c20d855b1129175e5e387bd0ada10ec2b145ad8bb210c621484311295168e20d88d30ad9158e47686ad06c6158c13745918f7a15b22c3c42906d515de5d4802f178e1a8420d80b3026215b647686ad06c60f342b1c36b081710a41bc850f0e690c565b687290e861d8c18a882f0d520d8c1e6836b0852228c205841a8ab714ac1b545538c4e12ea098cba9005e2f1c098454f9892143c355454b912622f41b44243909a0c6c326822f1076090a2a4c84d00621b6214dc5ef053608ca29fc451054608da295c8a3085114465e38ba9005d002e199800a8a0b10d42c743db87b6163a205c7170cee2f4c5ea873b178e1d14205401d821e006400a80a1003913e63ce892286d31b5c44483690b39138643387bb0395126e313849a82632ea4098431988361c5c33b831908fd137646388d489832db446c84788977158445c42d585aa21dc18a44a7805e2f1a098c4bb0262129a017cb6d005d12ee5d4884f0f7a2454253cb6d0c7a213205fc0bf01ed126e3de847f8ac222e45e3447996b209f2237cb590419115e5ac88b885470a8c427442d885210b448141f38bde07ca228c4bb109d0a8e345873f0a81014e54980530545081e15a8206869b0d641e58b630699007600a8019003910d6239847906610f6e31283db0cd10de6627837888633134329442d989a1f0a214cc4d06f10fa66168c3a87c32d8c2d143b998aa201a1b1cc550d690d3e62a8428864b247433d43158bc219ea185c4a70cf50bbe48e869c85d3178434e42d58bc21a7a164c8dd069d09f631885ea841b18c45da415f86162ed2029c0530bc9003e106800e82a316b44284009886a002207bc90b10a103ce16a89d509fe14fa076c5ed01ed017e00680f280a705440af403791ce050448b402181da0aac010400983ea0022010c021109a08bc18d80ed08320b2419e8803044a0f0c122841710c60bc401b827d022a095c02982430882017a168cc470cfe1e6c0c442c9887203b20bec223001e090a010c2c905d203b40a48849029e212c42288510ffa05e4164833d109e0d6c27482d10042105c0aa82ef00a609dc0be42ef8592214442780ed02f213a4422876d029221240a7884b0c9a09143d8800100220ad42aa8945096a1412174c85301da0fc40bc8271056a0adc3d842d1908a213c3b68849097e19642be81850bc617fc31a889908ee1e9c237870a859310e4076421f8d8a13820f9c5630465059603d82ef0e6205920c2c84f10421b9c38941478c9a087c3d840ef8cb21db4077413d846e1ee430740ed90a221540768845029e0524425853b109103b6076813d029e008209ec8450292212432c81f310aa214437a813d097e1db440d85e710f604dc37b814f109617ec3ae844d035e051c47e81618e16153a09ec5fb109d04de2f386350e8103be42784bf05a2231422640ed81de03b442840ef8dc2214a076c13d10aa07cc238857101da2b444de8473108a20c44198c550dc209141e18c250292212452280ef04d22a4c2bb8a9b0282249447381610b122f9c0c289d5029e29642b4887f05c609dc5b78907123a04ec5d48ad1137a09a45498a9b0ad221fc2398577124a239c3b1869f01da10ec0f98c37108a13045d9840d125604dc3a682df0ce6137416442778206134c2a4418597ce2154076843b048a052442481610b12040c56889bd08e62914134857703e60f0c0778a93124a239c0a08a9b108a04f43708c2518aa20cc418876d08e215c461b84d50efe13d4336852b059e2dbc4418b590e5224740a78a590ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x112c1a18727076206d20d2c81b096e15f40a582451096040c33686e102921c3c19e83b70f02121c3ab81fb10c2179c0d2823683f70f7419641d782ce2efc0d8c4d5104e1a4a0c9c89f0dd207f423d86c30f2a20aa0b3c4e30f1618320aec5d705262b440a78a59109e020442581850206213416789bf0a0a23fc4738917066230dc42884b7113e1e0c2f3849d154e16243748be702ba30945ac8193029e2134040815d029618d40c285d710a2213c25b884b0206227c3c18151091a15f4336881b02ce053c425866d10a212dc2eb85e70dbe195c3f780010391059e43881b1076e19d40f7816683630cf41e387af0492195a0c9c14b0c6a0524522856905da224c0c981a796da1d0c5d48763109a213c5df83150abe0c2c6228c47083610841ca856d0e5613e20b3c47b046d0576040814f10962134428884f096e175c0c28103113e1e0c2f386e9029618d40ae8193177d05765b68ad1093a053c4258589109e02042eb81850206213416789bf06622a9c52c8149148a15a4176889310a212dc336848d0f06227c0d3814b0c6a2d643a18ba90a0a23fc47387630526245c61b857d0bce206c5f3830b0abe106c210856d035e07f40b3815d09c612f436f86370f7a17fc4128823178e196c26e41af83be0eb437c824b04921ec43c7806101920a320d3c2070cad064e26a882709660cbc23d8692830b214c370814f14b2175c568884f103602044258589154e12742f38c2710a630dc1e88149148a0ae4341858f11fe239c1498917030a21444268783109e2f9c21d8439129a13644df8b590ad218ac07641858bae0a4c568814f14b2052452282b90d06163c47f88e7122e0204425866d109a123461b88510f06214c42784b70bce127455385890dd2206c0c28853040e195a0c2c14b0c6a06ec0c289bf0ad20bb4449819306c213544138785096621ec14a889f0d2618cc31c8831106611ec0d782908327163c47f88e710a60f446138be716b203b20c2c3ad10a21ba4425876d059e03be16686f9105903b65b687291752213c3b1874308c9020607688a9010103b60a48848810306140a7884b0b12213c040847101da09142b88a5913aa0f6c04d84ff0bae2144374881b17522b441498be7154e23fc24e85e7104e239c48480ef0102175c413814f1096179c2598851109e1ba440d8909030a03b412286e10e1e052c1db857d048a026c427814f10960c6c434832d045e0f742f881b103ee116a077c123029230dc1a18a450c1e1b841e1814b0b52224c61280ef05c626fc48c83e1116e14740ef885b16b212ec20683850bf5061607686e110a502060d38ad101da06140c988a90101069e0a488488103053c42585890ae229644ea83db09fe175c428884f0dd2206c1498be7154e23fc24e85e711ce30dc3708149184a2914307889305c6069c21d86a316b2167c0eb81550136175c4288c4701021e6c3ae885a83af15e42b0874312322dbc1c789be834f175c149814f14b227541ed88ff11ce1274553884f10a2179c0a4860f11260b8c522857d1096162427f8b590b3e069c2b08919137e1d7432c83170d160f640a581d6834f1b846128be7177e2ea42b888b7061620bc61b8155109e175c46a8465178e02043508590832703b43708852830b03b40a7814910920246434843906360554122809b07861c3c117833d0c9a10640a9814b0f62090c3d984410122015c03b8863046903b63d688a901d9058631f8699030903b60a7884b0b12213c076847116da213452c89d507b6026c27f85d710a21ba440d8ba915a20a4c5f38aa711fe12742f3882711ce12cc48489170292291430788930ec614740b0884f01da11c42eb829315a2053c52c89d507b623fc47389171752127455385e710a21ba441381490c1e224c3b1851d148a212c259858916da213404d84ff17ce05e40aa8153094214b40c98277137e216c61b89190c2600bc206841b08421aa45ac889b0ce61ef44768429069e225424f86571892081c0d3416190f605844df885b12322244017840d0836108461b856d0f7a19cc5ac889a82c3213c374881b0eba19643fe876d097e134c09b81af089a0584119419382f2179c42786e91036209c484885307e21efa0c2c95507d21ab41bc834f112a153c24f40ed915203b207dcc3701ad03b60768149109103b62eb85e7109a214442786e91036053c425819304ce15f41b7875d071e061432c876d097e251409b83170d1620c441984b90a0603b42e88149090a11dc303860303f6166c23381ff01f50dbe5688193029e0a4c52c89d507b623fc4738917093a2a9c5df84ff17522f9c4df836f11261d8c18588a717522b4452c83db11fe239c3b18c37109616245538bbf09fe0524522891916b215da334cb6d109a2ea444888d516b21d0a1c2c56b127e0b42133c193029e212c2c485d705262b4452c89d507b623fc4738917093a2a9c5df8b6d109a214442786e917522f9c4298c2707a20cac1d68c370cd226fc133813706ce0e0c1c2879d0b1a17bc20d8717116e2d64394466987a22db427f89d51752213c5688a5906de224c3b1890708ca236448c81491489064e04d85d710a210e419e841903be079c0bc845b0cae07d412482b5045a017c20883e70436064c3ae828d128604e41bd465783021ec2328c849148a1cca0fec84b0b9607f2309c09b0ad6) (ReplayFast.packedGroup 6 0x2d6401d86b10d6623d45f38b6d0fce2efc61b88f1084a1d4403881270b061884304861d04662a9c55e864104761c2449089bf09fe216c34681910e2a1d8c2af830b08361084024823b0556213c19e88510b9a172422782c102de1ec415a822d001e1a1a024c0ab0c361f7414d830f01f6212c428866d091a0b5c2c1861d0092072207dc89113aa0d645d4884f16da1884304861d154e2af415d83990e0a226c0988bd502c102ae01081df02f2079c19e84390ee21ec40f681f5056a08b4343872108220f9410d89430602012a038c033109a0104428814f1096208c41280210fea1fbc04d817903be013c0a488490556213c47a82d70b9a172422780710c36040c07d4071904a1fd44288033109a010421c81491092053c42585cd104623d43f782ab109e1724160844f0042026c0bc81df009e1ac435987e70fe623c40aa815308821c344298103046605c40b787890ba211aa027c1f70cce1dc2024c37301690106027802103021ec4010801d029e212c19e8439008210940bc872d10a6040c019884d10a2209c155884f07ce026c0ef81e70fde1f9c3fa8001045a1a1c124850b07ca012410d809101561fcc3f380711096214c0818033109a1fbc01088f1084a199c2cb87dd0b72098c49c84ef10de16fa055c45b03da07d418083ed0095013e0a488488097225c1464041856e0ad43d84033848a00cc424843910d500ce01982b7056a1ec2019c417065a01e41e18033045e09142158519084a208c41280210fea1fbc428817903be01040a587f30fce012c1968417024e01e41228033085610e40a780ab1096054c0aa88f1067a1cb4429823d0762013c44f86bb0d7a08ec24b815b082a173410d8357089e2302055c84b0156026c3bb877103ee087c16b85bb0ed61252055c3c3045e0452027c17907e9012e0bc83f5109d01060208597029e212a020c24503b200cc41384250786105c19e880d024e053c18d80210e8e02ac02b40338042077c010801d104e08bc21281790066010418d403387a6012c019831b05d5012640f804907a6013a0ebc8d90ae221020e7ca590ca2212a0dcc4cd0c2106d638b86a908360d8c4518587034f0f3421d826e83272d645b6874313aa21345d48131079614d42ea418586460c72091cbbf109a2ea45ac81230629001e0f6800682bb23642b888d4820f05743d740f395a2224c0c2860e81230ea41de83a4803b052400e40818f0600a641a8501077e13ac014401d8bae21440a7884b0102212432785e9106a007407986e110a6205c13181a702060244284879508d903ce00e80f301f7214c10381810f6103ce2eb885101e61ba440d884d003a0cf404088490c9e053c42585970bd220d42be86670dd6069c08387950d621a24342887d0bfa17c411b823105ae0dc40ac40f3803a0aac427401d8bae21440a7884b010221242f4801d0dc2214c30f81a6803b02042eb8851106a06d4374814f14b2291415c884b10921624423858f0cd6275448082c90c9e30dc2f4829317ce213422989bf01e6229448b81b903ae06e45df85d70526053c52c8a450572212c4248589108e163c42880810cd6275448082c9036a213422989bf01e6229448b8b6d106a1ba441e859717ce073c42986670dd6188416b85cb09c600744298192803b2ea42c680fb08361c5c00e879d116e2d6439441d7954e127413185e50a12141c38a890f10a6309c1e8819316b203b20e7c851029e212c04085d7109217a430f81a68373175c4288081036a20d420341b59092175c04085e910a2053c42582c510a6187c0d3c64f0bd220d42588262834b026c0ef89388103020442b806302aa1c720c9c3ad10ae05540b3418591522a9a031c0630f61059e032829e82bb0f1c0ac4081810205244244137975222dc09b884e82a32ea442786730d42106c05981cf0ad904de16a88d50af217bc23884ac825f0d0c17841238e7a069a040c8a90102175c4278ba915a20a4c0a7818502ba229c2b8884b020615f43368851096e179c2c486e917ce296409182451096040c2be866d10a212dc2f3849d154e1624374881b17ce29642468783059e30dc4df86e102920cc42828c25148a23fc5ac856911ce0bb41fb8893094a04bc425866d10a212dc081889f0f0615f42f3881b0e1e05441db814b0cea07bc31a81c908f61fbc467412f829618d40dd819309c614740eb84c9097a1b7c31b85ff104a208c32a865b09d9048e5b78697029606940a48a450dc20ae4612868316b2163c47f88e70e5222dc091858f11fe239c3948c370bce12745538719026e1cf44df84650ad218f2091c1230dc230941e18c37048a040c33684b70bce1ba401e8481090e138c36a82330c3214742ec88b1177e08bc4008167051206e2091c1b50b9604bc2e281230afa12dc2f381050f2a22c430086750c32080c41888330ea61d6c0fd4123858608cc2d387c90f960ec41a18703024620cc3a981fa825f212c081857d0cda12dc2f386e9025e07f423d81050f2a1a2445886010f0217642fe820310660c9c1f987b6836b309461b857d0bce206c27181b50a3a132425e86df0c6e17fc41388250caa196c5df8717083617bc16f85df11e505760c28081109e21340ae8439047d05760ae809a83f7208c30e82bd0a8d06d66128c370afa179c374881b09c608dc28e8167177e1dfc26a882710f6)) (q (ReplayFast.packedGroup 6 0x22a4553814105c60d1442d856b01ae0104007838f10a200cc0538021003a212c08188f107de0b0c42d856b137e275454984ff00ba22a4553834515a2296419983310282249447385890b660da417186e901f62f9c4138bbf186e1094092808f046a072c49d862716da0f8404084c1064a02c45ac889a81af003c1c789bf17ce008400e8a93104e2efc61b88af0b0a189c1f0808108f20ba423287170162309420d86e1084225742b18a450f7a139428840b1977e11bc5e385ed083610842b189330c22246a047c12502420104007838f137e212c081885111e20fbc01982c313aa008400e8a9309fe01744548aa7068a2b4452c83330662050449288e70b1216cc1b482e3014e216c5f38827177e30dc17f808f1096172c55e86090c0a052c16b408f8c4e0f8417780810af2210461287170dc2106c21085630f7a2f1c0af86690e722572040c34d02922912019c041001e0e3c4df833111e20fbc42886e900520e1c42581030b12296402e8ad1004200740ef8a93030a026c4548939154e1c240198081011e0da4449859d0b66072c0c8885d0885023e42880410dd2003c019838f0042026c0c2801d03be24e442d805d11522a9c5688a9314b20ccc4df8331124a239c18e8b590ed61da42cf814b024a15ac02e8ad1004200745498a5906660cc449288e702820fdc4128823109612545f3800f104e30dc0ac83c70f9e123c323866301ae0b5c2bc81270bd5020636a889f0e16044a019c041001e0e3c010884b020623c41f7809b10a21ba40c2801d03be24e442d856b152626fc198805d11522a9c3848ad114b20ccc49288e702820c745ac83f70ed22094411876b092a03ec014838717ce209c61b8425115e035c449859f010212ac36a80d90e16122c30a83c70f9e1ae424785790cc600cc612408180ba2b44010801d152629641998041001e0e3c4df8331124a239c42886e916b2212c08188f1013606140ef8939115e22a455387091126167c413858510b605041fb80fb186e1094040808f0c86094c3c58ad1003a2a4c52c8333137e0cc449288e7028221443748b5907ee06141f7884b17ce077c5df84ff1152216c49c8aa711220e442c282350e12224c2cf82ef01ae15e44208c250e2e1b841d68215042e106c13580b104c210842b18251148a00b42f18192811f2244047408180821e2c02e8ad1004200745498a590666003c1c789bf06622494473814110a21ba418e8b5907ee1da4412882310961dac24a818501f623c4014838717ce077c4138c37084a2e140408647013622a442d8939154e161438488930b3e023c2c0857b09b6164c3cf8761184a0b2c31840d786621c2444985610c4e05240c8408f977e0bbc3c58be7186e08dc002823512762db43a185791082309438b83ad0142043c20d84210ac61ef45e3866904322442040c7cf0f9209b202ec04110a21ba40078825104623c420e88350f2e1e543ee831d0ed21dac0a7884b0dd6199c2cb84f3092a123c3e787c903760564245829b0279010642886e9104a208c478805d106a053c42586670b2e010424687830a0206ec27982c0808301744138453029e212c2c48a590042007454989bf08e6027402089bf029e0cc2020c9250a5e2f9c0078c3713aa16cc27f86d7023a0fe448b80411096162452c801d15260d640a48a4480bb053c4258a590b12017442382b90292291202ec021029e2f9c0078c37104e017455388a880bb2b4400e8a9314b20ccc49288e710a61b8401b80410e12224c33e80808083214c3708b6d16b21ca41d6832b07a2309c076874310ae086409f808f080a15e4482810b053e1c741568545013e0172014c8510dd22f9c010801d1526003c61b882708121f8c40a80fb00522b4402087f1029e296419980d70eda26fc1988925006e020206bc021003a2a4c42886e9005220540a78a5906661f8c07d84090fe201045688be7001e30dc413831d01ae249401b808196b22b4400e8a9311522a9c05b87090101035e42884690c4a0cc43aa89d509b226fa05bc853075a215c04781668103239c42983d1184e2efc5d480ed03ca224c185830301b9010640a86e110a500a640a88530dc2008442886e90fc603ec40a840903be00a45d486f100da0c7442987f1075a02dc3ea845e8053114c4df84730042076440a885310a21ba43f180fb081200740ef8a930fe20eb40a7884b0b122964341885b0052117c36b8027010216ca014c021003a2a4c22989bf08e6027442886e908121f8c07d881510a6053c34189251096296406b85970cce0eb43f881d903be04c449085b300821e0c01380288263114c0a7884b0b12008400e8a93137e11cc04e8435124a068406b411d952624840b181a081af008400e8a9308a626fc239809d086a249429783f9122e205442988510dd21f8c07d84090fe22db4413881317ce003c5df8c37104a212c37586670b2e07a43ce858d01ae106c38b88b716b21ca207dc00f06860cac33c40418656109455e8799115e072c30480a1090a089c1e2837a8067010401940ab8b0a232c0da4071984a1782024c849076a00ac0ab4041844e137c1c085be80670cac03a811d0e9d003e0a58033109a0104428814f1096208c4128021104e1fd43f78439013605e40ef804f003a2a4c52c83330292291415c88490b12211c49282ab1752213c128833d0122) (q (ReplayFast.packedGroup 6 0x2122006c021003a2a4c568805110a20104001800f104e1094006802310a6197c427807900ba209c007800317ce2b44011804110a20034429865f109e008400e8a9314b20ccc15c868302822494473888317562dbc61b8b5905ed01e6426822f13aa0c6c16980cd1115008e370884c801b21440288003109a0f0c006817700f6054c2128081001a05b40bb843b000601444138425018621341e181530042077c117831b022a14e418f8023012a1d941a080790252228411a812b00ce01dc01c809702d60b940b480f1000e14c2040c2cb067e14da03dc43b074a0cfc02a400d80a2000c42683c30876054c010801d15262b4452c833305721a0c0a0892511ce220c0ef8be7104e08bc0078bbf186e109403d800d067e24ec16588a10142214c612831b022a22a404d82d30046199404a8b59154e076c06888bf055a072c4ea8ba901e624043b1858d08fd01ee0288003109a0f0c010801d03be10943d8806100f60cac165808f0f5d01ee010843b00a2000c42683c302a61ec4030814b1096077c04f804f03b605243f187ed10a2209c117842510a601ec010806280f7213c18d811505a601ec145803d018a0b943ab828d05461db4228853f0be21e9c23b808081431b3c426408f86a20d4c0cb40818a3e128a02ec0cb109629642c4850c80a3000c122884c807300e4028404180060104212884d068624ec1e1824500ba08bc28c8021048a0f0c3d781df04b2096c038c09b0d2101764268245078608d42a4404180060892019c09d124a1abc49a8846805308cc1618488804f1c74263400380060524424401381ce0c1c05d40038006213c09d4003829e01745688021003a2a4c4548aa7000600cc0018021008201744258103004e22a455384ff0876162452c8ad10052007454982cf137e0cc4384836911261f1c04780211046209442886e90082212c081802710622af4304860b0c0a026c22e81bd0876017401481df11e21e0c24682cf08ce24e43e788af057a08142e585470db60b0c251802d002500ce4ea8149039e183c2ce4003804201744548aa70006008402e884b0b122964568801d0292055452280710066135a001c003137e055401940718042007402e8ad10082212c081802711522a9c21d8029152612341678071137e035c1ff40338042009c020884b02060524428876d0fd600a4374803301020084425803310a21db401486e911e2190425a84270c2e18740f585f102960b5a040c89f128a1a242de84f1031217c42918525029616da019c8570e3a018a001c0210082214427f801d15262964199884b00ba2b4401486e903be0cc400189250282239c17183e10066009c020884b020601745f3802103be003c4138c3713aa0b3c04d885b127215ac04080210136077c49c885b1096123433688510f0610ec4788425065602840d78467024e18743a48075046210fc3ad889f01fa02d2040cc2501722d642b0403380661e6433e809b01ae121445787f9002e24e434580d9007d00ce02e8ad1004200745498a5906660cc449288e707c2050417180270876212c2c48be7001e209c5df8c370f8e020423c82d50066009c21d80411096162452c805d17ce008400e8a93001e209c5df8c37188a311c287873d072a20bc3ce872b0e2e106c2b687bd178e057c5688149016100ce019801d152615cc20d84210ada1844237895d02922912019cb59006503663b6877481af0084411882510a21ba4020884b004e20c43218abd0c12182c302809b08ba19140de802903be23c423387cf040a113c249838b01ae212c39b85f102960b5a06bc25501ae052c0a140d7915e1fe449c868b0a361c7a05cc47908c902c6522895c800701745688021003a2a4c52c833306622494473814105c6009c21d80411096040c2c4802917ce003c4138bbf186e0c345d48003188a311c287873d0f8a0e4c1ca80f50c5e1e74395858d105e023c040876311aa156c2d1400380420c345d4805d15a200745498a5906660cc449288e702820b8c013843b17ce003c4138bbf186e000c0a4819101622964010801d004e10ec02e8149148a15a445484ff061a2ea45688a9306660cc449288e702820b8c020884b020600a45f3800f104e2efc61b8125090a01c44ea81cd07c222dc1928b59006502c645785850c4e16343b18717083610842f7856d184a1ef437084a6811f2754246807080672ea4019831880e3008404d887310a21ba40ef88f10f0619b4167801305861df444f876f099e01bc07480b88027026c0ef80010d12221c06481550f1d000e00a80210026000c1868ba900ba2b4400e8a9314b20ccc198892511ce0504171802708760104425810300522f9c428800f104e2efc61b809b0292038c3b18a4503220c2c2b4808f059e14d40388b590aed023e010830d1752209c5df830b10e61ba400e81df001e30dc443868b16b21fe418c8627006501c6215824506360eea019cc250dc215da013c021003a2a4c52c83330082212c081858900ba2b4401488510dd22f9c0ef800f104e2efc61b88f1070e0fbc1c789bf066224940a088e70066029c16185b31152216c1b48aa705c6023c013893901c60c8c186888717520b443d28b5900e1023e020805d15a229644258589004200745498333001e0e3c4df8331124a239c4288033014e040c47883ef0586275427f85b306d2) (ReplayFast.packedGroup 6 0x3e4010407183be01c2003c1df000d05860bb87e882bb075c260415b82ba00ba050c0a110a1021e549808682af291402e405394b2212c3e38052828f051c0d3401d803a00820a3c36b00061b72028c05110a90226044885480f701ec42a406780ce2152006c00d10a9050e0d88854827f000c1dc413d84ee2152098c53b10a904ae1eb88548023000c0084121879e215208ec00304c904662f98854822f197442a411385f62152086c30510a9040e08188548217134c42a41078eb2215207ec27b10a903ee241885481eb1bf442a40f38f2a215206bc81110a9033637f88548197204c42a40c18bea215205ac5f710a902be3748854814b1e5c42a405f9066215202dc83110a9003e39281a90895000e1558003109d002600e80208007002421c800f02f2000c42983f102a605543df400390a221340a7884b02922124001823b0206227a004c00f04a210e4052800900b6003c21c81550c9a0f0c12881530e1e051c02f8242814b21ac42440098872016c40a800f04a210f4155800900421cbc0ef870f014a00841a4821b04ba097c44b8541015d02963d881808013016c0658349001202940608439067a016c1d8800f10a2053c425889f0b2a1af4359889f0d761b542c18575016a1702052c22f05560f0c007825110a205e421e853902a61ec422080a502c9032e004822f0832030421c833d00b60ec440a83c3001e0944428821b02961c3c12b81150d66227c36a857503461c6a004c1790872003c128815502a611041f5870f0476105412f825d07660cf4048885101961db442281df0136002406640cb847610e4007825102a6055420a821b00b62054387825f04ba0aac21e817d0dda01bc42281df015d03061f88179087209c415b82b50f61016e21c885307e205e40aa81530f7d003e00780210302000c42982070f61003e21c800f0d9e214a007c021029e026c0a48849029605541e1833d001e0cf401081df013609141e188510182016c41a854d05c207142dc87e5034a20341a3405b8182053c42581491092040c010809b08720cf41d8881503be05e40a582450786079c00e8851087a116c02d81f50eda1184269856f06421b84065859908ea00f423e87c104f21a940e088b4819709140ef86d504661e0400086890bfa0f7c3d88231022a01843c8400f88320c6c117853d101a0cb4007812700ae18ea060c14f109605244248103001a10e419e83b10042052c42880cb00b61db447e85150a26145c3e089290ddd016e21c809b08b607d40ef81790786079c00e833d0fca035c3d88061051a038c09c80c100b60f4c1ea807d0989035e0fa824503ce026c0ef8179067a10e415a855507d60bc4048825d04be033638385ae819720d432485070a12035a049c7e50125003e42682450196106411783c3003a077c0bc833d019a24ec1e9800f068d03c600c801510a6083c15740ed8922215206ec8491096162452c8a4501b22b4428084fb13aa26fc27f835881b321244258589148a0ae43418a5900ba0da44ea87f70ad1035e40a8336819b213419684170196106411785328127214c49c87f10125032e42683c30ab901ce0ef835d06be083c38e80730445030e2048550815305e4054885481771b542ab40b9829e212c2c48149109102a60bd800d088902863c182c30151027e17c82150481024e1d6845e80cf003403340898be600341c6406789060e32013c09f055a009a02fc17902a60554220834b0822000c20a87b1045200040a7884b049a0524424802103be007420c83c304ca0ce43d78417065a218c0948093018604ac08c839d022e0e6c12e805f02421f6c03382e7033d017e428876104e602ec0d24003804205e421c82ab109e0cf41ad885109d2106404480b9029e212c0ef809b109a028441a84530006040c2f9880f0f2a1f740c287e51272017c1e3815302aa1ec42248441045a216449b405f909a0224155884f0142114c0ef809b10a220d405c814f1096040c21c817909d20cf41ad85f30006203c3ca87dd030a24e43f281e7063a1bac20c859702b2054c0aa87b108921104116805f10b20fac11a87df1286149c261844b116502860bc843900221ec2044c17908721ec400881790872026c3d882b5109a053c05c814b08b607dc1f582ab0ea205541a581ed03ea054c0f384490122217c2d586f3056a213c40a843d029e212c428800104360224050876d0dda2512050c21b03ce10e4048817907d61c1c0a781df01360a3420c87730142097c17e808f08960f9205dc7fd12a502e60a48848816b20fc2f840b18b9e1712050c897081222b41f140978a4614942db408f8296041a043c6d7023900de49280368107215440a87ab106d020642a85f3001a1ba441a844480b301ac02c819c80a321440a7884b00a20d0c0ea808103ba04340ea80510686008400e83c300da067c043806b08c50206424853b108a00740ef83c3045e0ddc0ce8059010501ee36a86ff088901460108835001a17cc2bf806d003a077c0ea807c808301ac02c819480730074010402381be071a007c0670072066a006c00f001a23c442880410046213c20e885300061b84426402382aa01444138003109a08bc212831b00ca01ec445807707860d04011811480f7213401882d280f32d642b8803b0d2d008e49d8829059500360a78023001a052452240238292)))) (q (q (ReplayFast.packedGroup 6 0x245688025109a214c0a4814f17ce09140d2809b0026077c006828908560a0c0e580790042096412d807080f304bc0d1817b0ee20f0c03c407f909a09140ce4079804230945b7884d00f215c45ac801d1526291415c809d10921a0c40488e70e522a9c38488930e8606044178841045e04ec0cb8ba913aa23540e7811b0c4e106c3538819033d018e42b806280f71a3c0104067986e0722032c1a5002606ec084806680b3004c00681a5010602940d140518be2025a01fc013001a1e8c3d481a2804f004c00680a902420d9a012c021109e0c34036809b03be009401f806505e60aa43d840258042213c1868071004a0084427830d00a215640108153004e213a028c2f5109d004e42880128093007405c88e7010e051c568402b96b21582011c9bf09ca0732009c021015e213c03681b102c21ec442b884e80130084045814f1096002442981a70056008c0068667010206f40ef81c1109e06c406680f500da168402482390a121acc461864b01360584016852900261b2c2d8834101c6111c072830f062211643af82270b6a107c2098101027213f43eb40498042002442981a70116014400681c1019a053c42580f50b4200740ef8667005602ec03d81a90812059410085831092037c316817f05ae1b441d0804880a300740d3800910a6053c425808b001a02040e0884f019a03d42d080510042002442981a7011600340e080cd029e212c07a85a1036206f4040884f03be199c011802b0a121acc461864b013600b429486cb08462502028c07b011206a2011c01d0042069c0048853029e212c0458051015e033407a884f0b4201b402c800d0cce077c03f8509020e06bc10085830afe008a03fc0210056069c004885300a203d40a7884b019a168433380af109e022c32581d90292212408181a9113e230c01684e680b30084028807f036e02bc42781df02da016421181d303650226010800d020608042bf81f880a3002442981a7011600340e0402b909a00ac1128051004200ac04484fb014e0c34223845481130084015806d061a21340d3800910a6053c425808b001a199c02881c1019a03d40f385a1088e192c0ec8520805700244298081109d002600481ef015e022c0158015003200340d3808101860682015c021001200ac04581ef015e02241278099088e04440048145001207bc057808b0a120374049814d044600041d180ed081200340d0411182d207643b940dd810207ba04cc1ef010207a2049c009011607bc0578089049e02040108061065604440f183af051e026443c84090125026601080990b49024e08c800d034102264268245065600241d7884d07861eba004c11f004207bc0a7884b1092002404580af011210240ec813103be0cac06e81850125047e370884c81bb02040f7400b88020782004c1ef010200840a78a5900122a4c0058333148a0ae442588490b12211c4928147010e0fe406e82e309f62f9c05381ef015e022c0ef864903e600840a780091526037408f86e103f9047e01081df0656140427f814f109621242c48009152629641998a450572211c4928147010e275427d89bf01ba029c5ac83ad0faa07ec5d48763023623540bc87bb0a8a2a9c099811f02da07c403f8423036507ce0fd8ba90ec605f400681f283fb2db42ee41fb86561014010830d012507ce0e0816a83df0b1401041e7804202bc44081e683d3006c00b8853042a0aba0f3c1b1015e084a0eec4570ec6046a028c01100a10206008808081130044044407b802201ea05dc0110175020e008808280cf0044033400d80220032055c0110155048e0088123109d05460088150826f004409b41438022050a0edc01107be215209ac01110a204d442a41d7802217ba0eac01106310726008856c838f004421841c5802215da09ec01102790706008844482630044098412b802204aa090c011024106f600887928233004408c41178022045a0ddc011121d044e0088112821b004408641038022040a0dcc0111085042e008810a836b004432f41078022041a0d8c0110f6906be008880481fb004407e41a980221f6207dc01101f503b600880ec81eb004407a40f3802203ca06bc01101ad033600880cc8197004406540c1802203020d3c011085d02d600880b4815f004405740a5802202920d2c01110710156008805510a9068e008858a80bf004402f405b8022016a045c01101150686008838c82e3226c0b8815f1752206209fc41b084204fa0cdc11b083505e654984bb033623520b8c20d02e104fe47686ad081604fa08ec68305720524522401182f210e408e8011056e1ec20cfc8d112b6176c09f419d8ca6213208dc5ed081e213a07fca93108203fc13e403980722a4c08d415782ae21220cdc4e10731065e0698274832b2efc45f87168327129428e418190820b520bec30b10ee14720b5c41b016605aa0b8cbc7037105ae6138853186e0f440b541478ad20acc480411b948a21241348569028d04161848328808301040518462817f214435881050236212c2c48a5900ba0da44ea8569017e26fa0b7c149109105ae354852b027d051e384854a82870cec3c38142800716b4001842c827f051c09f836282d324c442841678fa221120b2c59703e5003e391800e80e7007403940bb801a02ec42a4029913e00a20b1c1c910a102fe05f885081f3) (ReplayFast.packedGroup 6 0x1264394874307a202dc3ce81368007008404d802516b2008c0b7815510a200c4028817b02ea05dc38e83350892000c42583ad0296023c107826b0df21d4400f84470066008401d8b6d0ea21e7434b84e3001a2f9c52c884b00122b44009801d1526077c55381a50206068c0a4800e806700ec5b6879d0d2e0f4405b8c2717ce29640048ad1003a2a4c5538149186e291415c803311ce1ca409b874302ae017441689d4801f1bec522805d0f4a2ea415c87430d0600cc46a870911ce07940c9811b0836108403387bd178e2efc007813d0095007e006884b002600140468095041606ac11b83670e9205cc0d288bb0f4a061c2fc81830c51000e0108023075a05d40bb844902aa1c74107826b066a01445b6803117ce00745498a590666212c012885100122b440b78b59154e19b44ea8625101200dc47387290006007c070844701c6151417f808d012a174c1b3814905b2040c522805d039e023c1778c3712021d0c45780ff0c4e1c5c0b8813e803f00840018b5900a22db40128155004621440048ad1003a2a4c52c8333109619b44ea86251012239c3948037075a05d40bb84490e3a083c135833500622f9c0b78aa7003e005c43382ff011a02542e98367004e0b64081843b02920bbc61b808f148a01740e788af12021d0c31380ff0422071200fc02100460eb40ba81770892055438e820f04d6000c056884b0cde198c33688eb03ee0cd40288031004a05bc04d80bd007a007c0218045054e052c01a817b0026003421d81b9004e035c06580cf043900d637c85c10b8e0a6404882a480070084425866d03ee008c1d6817502ee11240aa871d041e09ac19a80510136000c00f8043008e04b40948035004205d401181550e3a083c0bb8449075a007c0288043008e04b4094826b066a039c22380e5011a0a5c45387af0782170c03d837f10bd00d606d8035011a02542e982db06e900d603b8234800700845ac805116da00940aa802310a20024568801d15262964199884b0cda2754312880911ce1ca401b81f7075a05d40bb84490e3a083c135833500622f9c0b7809b154e12a401a80d5088e038c2a282ff011a02541cb85d306ce0524026810300ba073c04782ef186e1d0c45788410c4e1c5c0b8841b11da108400140518dc2008a018c0230dc22132011c851006201c4612885302aa00940a7884b004630dc0298051007d008e010801d1526214c004814f14b20ccc568803116da01c46128b5902aa009404d89bf10b610d42a28037004501463fe8149109100fe010803f018202d444f876d029e212c0d28013035e08cc0a486890b7a015c0a5884909e20624028403f8eda053c42581a5002600340e081a30292017c02d884902961ff402c84b500ae140c0f584f1058e00fc3d082b080a700745498a590666212c0048ad1034a004c006817b0e3a06e40a48849148a1ff409e82b900b21a0c1c48857101200dc4ea88e702ae2f9c091402380122b4400e8a93029e296419989bf086a20244738729034a004c0068aa7004605ec0ba81770e3a068c2248149186e0d0c01c86fb0e862f9c03c40238042026c42d89bf0012053c0d2801303be00343b881ed03ea30dc029843b086624240da8be70046030405a80f302c62752029c00915a20074549814f14b20ccc21a880911ce1ca45538149148a00e42b487430302015c5f38062804700840048ad1003a2a4c52c8333137e10d440488e70e52026c42d81a509fe077c02987430302210403c806d00460a3444d80f902be066c0eb40798042026c42d801303be0e1409b406397522354420801d154e04dc2b2889b02a1015e031802080630084038885316b200ec012809b003a2a4c0ef80b910a22f9c004814915a2053c4248a451096296408182b906661a0c40488e707ee015c3b8805d0b3e01e40188021004a214c0388851029200240a78aa7003a2a4c424884b02062d64612809b03be015c3b8807913aa073c5228a5912020174027803b15a20ccc15c86831012239c1fb8be70ffa04f40328bbf087630dc0a5813b0ea22ea439584a50326075438b882f188a311c20d87c50726067c317849a8063216c26b842b0ac2008404d885b063615c41228c2503be30dc2688031018a15ac146806d026d01e6010831b10a20914012809b0026077c06480d109a210ac40f80f70256227a02ec849148a0ae43418a59109621440048ad1003a2a4c55380bf0072055c4df89d50ffa04ac1194057804200940aa885300e20c6c553801d152621440a488490012053c52282b90d061c244258ad1048a0694009800d02f61c740dc81a304520d0c09783c3012207441d9843700ae008404d81df01c2207c38087fd025606ba02bc42b00ae0a040ab8893006227540e581c3018e041202bc021004a0554429807110a20024568801d1526053c52c83330292212452282b90d062024473800d002606940bd81b916b2309409d8ba9094a068c0a58be7186e074403c802117520c6c01d800915a200745498a5906660ae4341880911ce0fdc4258571013602e455388eb0cda015c4ea8701120201742b581d50b3e04dc5df8561027a135a03cc7510e5600ec1fb81930b3e0f0c1a1871d04520c6c4258571048a02e42158281006208d42b582090442075c09b841b0ac2065409e82dd09ae198409380fc80e301fc01088a710a2)) (q (ReplayFast.packedGroup 6 0x53c0a4815514b22124522833305721abc34188e70e12050444982e30ad6008c313800b06560d04612817700ae2ea43b1817d17ce075c20d811b16b212ea005c00915a2000c33e80230c4e0554005805710ae1c72005c021175200446128003002a006400b856b00122b4400e867d154e2a4c0a78a5906661abc47381491092291415c868302821c2444982e31096001461b800101360f843b1817d00362f9c417800f01560a740738bbf027a002a011c14f1096052442480170206001400e8a93001a2a9c0c881cf137e27543fe812b007e05ec041401b80122b4400e80030cfa2a9c549814f14b20ccc35788e70292212452282b90d061c2444983e1002a00642b5814105c630dc0928be7026e2d642b040118042005c0048ad1003a000c33e8aa71526053c0a48849148a0ae434187091126054c0a5800103be10141aa83ad0dc22ea400d83ad00020074202814f10960524424801702060014001825300262a4c5538191039e26fc4ea876d0ffa04ac1668233035e227c04786890bfa00440d688548037189c017801b02b2023c1e3844902ee01841e4806b08c5006e010800915a20074001867d154e2a4c0a48849029e291415c86830e12224c52c83330d5e239c000840517521d8c08d800502820b8c0be884b002e040c453814b186e094c04d84ff002602e42718be702a2106c05981c90f7a2f1c5df877b03b604f44df895d13aa1234336814309aa0b0c0cc84af01d20c8c08b8773005a00a200bc02100122b4400e80030cfa2a9c549814f14b20ccc35788e70292212452282b90d060504384889305c6212c0aa88a70296001461b80010812006400a809b0026077c4298c27055e03c41cb840507f610041d686e104361c743c7804f03da07d415080170c4e06440e789bf13aa1db416684f10df2146c2a140178dc22db448388d917ce04da007c00915a20074001867d154e2a4c0a78a4505721a0c38488931096005400c856b000a30dc41781d70156106c5df800f027a188a007c11b000e00ba005c02103be0afc0158136800b213c0aa805710ae1c72000c003001600040aa8340800300cc0108aa7003a2a4c001867d0ace00240138853029e296419986af15a2239c1fc884b002a00642b58c25186e009400784ff0026077c0818035154e007454980030cfa159c0048027029e296419986af15a2239c1fc884b002a00642b58c25186e0094005800f02a6052452282b90d061c2444982e3000208e43fe8223137e215c5f381911752189c3b1817d03ae106c08d8b5909750006010800915a20074001867d154e2a4c0138853029e296419986af11ce159c1fc8149148a0ae4341870911260b8c00581531096040c00a80190ad6309461b800f0026077c00d81550446005c000885717ce028c07d8233175201bc3b78b5913aa12940e7817d0c4e075c2b08004802f0ecc001800b02a60524111800110ae08b45f380fb04660e7c0048ad1003a000c33e8aa71526009c0a78a5906661abc473856707f20b8c00a80190ad6309461b80130046118c3ef806f00d2104c20f876f16b2005c15089d50b3e00c409b401b80122b4400e80030cfa2a9c549814f14b20ccc35788e70ace0fe40a48a4505721a0c384889305c6002c0a984491096040c00a80190ad60094007801b011e1ec4000885717ce08cc5d4876302fa20bc0eb80ab08362efc08d810b0c4600ba01ac1b501520194079807d0d661ff403689bf17522d6421a83f70e12224c252817d17ce02840eb89d508360d142a9811a806705244244031839e0eaa013c0210006043c1c18153004e0eb41b6815500e5009e0018383021e0d92012c003001600940aa8340804b213411783c30016054c126827f000d008e01081df003a0102005c021003a077c0bb800a800f0084122822f078624ec3d783770826107c2988007010a01a4231401f986e1b8461281c680370f0c02a833f0f5d005e01081bf000d003e010801d0006077c427806d00fa05dc0ba81550f620d0422486fa8017018403e400583ba106a001c14f00422d640288b6d004a008c0aa88510062229c04d81df0006212c0b7814b001200740a4800f0e862b445498a590666047401b804f0ea21e740028447075a002c4048aa70e12054c3b881f503da2f9c009832b00ae2ea40f288d5002e046c5d4817d10961ff401f816a802f059c146830900de01841be844904461ebc048820f09fa170c1b3841306da23dc0c78246801f2964425800915a20eb4009801d15262a9c01c815700ba26fc4ea876d01dd001601083ad00160024568801d15262964199816f023a202447387290292212c04d81df009e052c3a8877103ea07b45f38017000a0bfc19581e90206017461b87430302210400d848502b20f1c007401b8042002400e81491096026c0ef804f15a22a4c55388af046e015c5d488d50236054420d889b0842072431387bd039e06445e389d5137e2efc27a84ca80170084189800a801f0e0400d80171096089c3668075013e217c093829701620e9a001c02100a22db40188be7003a2a4c52c8333109600940aa802310a20024568816f075a2d6404d801303be0034553817b02ea05dc38e8335089200041078003087606e40548027021a044c613818d031629140758abb057204d4357868309ee23f428b85150092036401b870b186e) (q (ReplayFast.packedGroup 3 0x1dc40bb871d068208ac08a8285000d003600280d301a2200a005c005109a15c4553801d1526000c33e85670012053c52c83330d5e2b4447383f911062dbc0a48849148a0ae434187091126241c46c818102ba00042048013001a002c0bd8909186e2f9c5ac86a7027608340a8400b8042001442682450002002404d81df0ee207b40fa800b07fa100c143819c8017000c002884d001215c4553801d152619f42b3814f14b20ccc3578ad111ce0fe44418b6f0292212452282b90d061c24449890711b206040ae8015003215ac5d4815b02362f9c20d80b3003d00160048ad1003a000c33e8019002a2a4c5538c37000a) (ReplayFast.packedGroup 2 0x8510002008400488a88003214401080010006213c20183fd0012001442682450136077c0038003109e055442b871c800f1dc40f681f5050e0672001c0210012053c002884d048a05540018ad1003a19f404d8a9303be2a9c0a4800b0c4e073c4ea83c3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000001000008000000000000000000880048020000820080080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000001000008000000000000000000880048020000820080080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000001000008000000000000000000880048020000820080080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 43, 53, 59, 77, 87, 90, 103, 107, 183, 204, 230, 234] 0x44000001000008000000000000000000880048020000820080080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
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
