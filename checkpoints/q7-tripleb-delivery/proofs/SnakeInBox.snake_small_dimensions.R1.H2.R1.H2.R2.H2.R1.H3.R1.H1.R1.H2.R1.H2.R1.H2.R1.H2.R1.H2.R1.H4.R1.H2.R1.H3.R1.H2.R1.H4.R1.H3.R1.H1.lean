import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x102159) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xda19416825)) (.fork (leaf 0x12223c46889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b43284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x13783e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c678c7)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14685c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11d80a)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf5de4258)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd55a3246)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c31847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee5d5254)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe61ac32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be33c4f88f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12789e)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde1ac33863)) (leaf 0x1b22644b889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11e88c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12e8ac)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb956b236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x87)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469853)) (.fork (leaf 0xe619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120890)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61742d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xde19c17827)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728e3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b235c2c857)) (.fork (leaf 0x114197) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc05792f0)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a232463889)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x16a2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x124818)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be35c4f897)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x420740c815)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x16626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1a433847) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb355f2bc)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619c32863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432855) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe05b9370)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6604c)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf3de0258)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469895)) (.fork (leaf 0x1ca1d432863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcb58f240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d412815) (leaf 0xea1941a825)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1942682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbf57723a)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12d8aa)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1151c7)) (.fork (leaf 0xfa1742d855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10a16f) (leaf 0x141852))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd5da4346)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1622b41882d)) (.fork (leaf 0x16625c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c69857)) (.fork (leaf 0xde1a433863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (leaf 0x1722644a889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c698b3)) (.fork (leaf 0xf21d432855) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdfdb836e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc357f23c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xba1542681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x10914b) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba56d236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x2022043f871) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c828)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61cc33863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3ac578ab)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xca58d240)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130830)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16228448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644b889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc32855) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d21c434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc157b2f4)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf8dea25a)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1161ed)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd7da8248)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb8569236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619c31843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc8589310)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x11718d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a62cc49883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd45a1246)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63897)) (.fork (leaf 0xd219c23827) (leaf 0x139842))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc7587b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xce19431843) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2b44e88d)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe0dba372)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf4de2258)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc6250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21b43282d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x121812)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x118a2f)) (.fork (leaf 0x105159) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15a29416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11d88a)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12d82a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd5da4246)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c31827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234467851)) (.fork (leaf 0xd619431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de33c5788f)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344580d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f82e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb824c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfadee25c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb9d6c236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31823) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x128820)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc9d8c240)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4888f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee19c1b827)) (.fork (leaf 0x16224446889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xbe15c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d439835) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc0d7a2f2)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf85e925a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10f1ed)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x11518d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a626c49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11a804)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c32863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe0dba24c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be344678cb)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe65c5388)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21b43284d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcbd9031e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf61742d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe16c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc2d853)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbfd782ee)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf75e725a)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19231c62889)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c16f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd65a5348)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde19c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021f43d875) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619431843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2dc4f897)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a625c49883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1bc34867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d432835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b924c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbbd702de)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea19431845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe5dc4250)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf616c2984b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc32863)) (leaf 0x1722644b889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0xea1cc32835) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xf21a432829) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e80c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf95eb25a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1181ed)) (.fork (leaf 0x1021c437831) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb8d6a236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3785f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635469893)) (.fork (leaf 0xd619c31823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ba2844e89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x120810)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21742d84d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2246)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1bc33863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeddd4254)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467891)) (.fork (leaf 0xce19431823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12781e)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x18624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf55e3258)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x106a0b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe6dc638a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718cb)) (.fork (leaf 0xe21b42682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x102dfe260)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4e7e98ca8a03b3f4c653501b9fa6329280ccfd31945405e7e98ca09f933f245e050159f922efa809cfc9177940467e48bbaa01f3f245dc4fb39f662eca806cfb31761402e7d98baea0133ecc5d650079f662eaa7dbcfb7172940167db8b92a0073edc5c850019f6e2e3a7ffcfb717193ff67e58b849f733ee45994ffb9f722cc27fccfb9165d3fde7dc8b2c9f8b3f145894fbf9f7e2c0a7facfbf16013f067e08af49f6b3f045794fb195ca3ec47da8ad69fe73ec45694ff19362208a7f7c9b10dc53fb64d886469fd726b42f44fe9935e01527f3c9af00a53f9621689bc9fc725ec31687809fc326d404f844b01c93f7e43889bd088610427eec42308253f6e39e8a630e753f664d9803d01813f5e1c98f869d333a647c34fd581d226d27e9cc9d1f2a327a736c9b501ca39b40754fd191c2238c7c44fcf93720d1c73a834e9f572c2c5868fad8c5e022c4dd4fbb8c8a028c4db4fb797123e4c5c54fb3974e2ea47d7c6e1028a26da7decb9714062e627e1cbc302d22f127e4cbb51f362eda7e6cb7516e62d244fd8b4a9f972cdc7e58fc71f722dbc7e68b2316662d0c7e58fb91f8a2dbc7e68b7116ae2d645a48b4b167e2cc47e48b209f9b2d845af8b1913ee2c6a7e5cfcb1f9a3ee459a8fc7164e3f0c58b8fbf16123ef47d78fb31f6e3eec7d68fab1c96392454c4fab9f562a9a7d6cfad15693eee7dd8abe9f6f3edc5664fb39f662b727d7cfaf15d93ef67de8afa9f9b2cdc5a34fcb9f723f1c7e28b5b16ba2d245a58b3716862ccc5928fc996262c2c4f78b0c9f633ec45608f8f15853ec67d88ac49f732ca47cc8b2a9f8f3f147e18b149f8b3f147e38fb91f6a3ec45738ae915c22b5456b8ad1158a3c2c5614fc79f822bda7e2cfbf16093f0e7e18fc11f7a2be27e1cfbf160d3f065778f9715e13efe57e8f9115fd3ef67d78fb915d53ebe7d98faf15b53ece7db8fb315953ede7dd8fb715793eee7dd8fbd1c92391c54b4fbd9f562a927ddcfad15653ee67d78fb515b13ebe7d98faf15913ece7db8fb315753ede7db8fb91c8e391454a4fb99f562a8a7dbcfad15613ed67d78fb1158d3ebe7d98faf15713ece7d98fb51c8a390c5494fb59f562a827d9cfad155d3ec67d78ab71f623ecc7208e3f151d3ece7d58a9c9f633eb45554faf9f5e3ec47218e4115213ec67d58a9e9f5f2ab47d6c9af15513eae4d58a9a9f53002452d800a9f4f002452c800a9f4b002452b800a9f47002452a800a9f430024525800a9f3f0024514800a9f3b00144ed80069f3700144ec80069f3300144eb80069f2f00144ea80069f2b00044e980029f2700044e880029f2300044e780029f1f00044e680029f1b26c44d689c69f1726bc4d589c49f1326b44d889c29f0f26ac4d789c09f0b269c0054f839346002a7c0c9a100153dfe4c9800a9efb26440054f7b928a002a7bcc94300153dde4a0800a9eeb234c0054f7391a2002a7b8c833000d3dbe41880069edb20bc0034f6b905a001a7b4c82b000d3d9e41480069ecb209c0034f639026000a7b0c81100053d7e40780029ebb20340014f5b9016000a7acc80700153d5e402800a9eab1bc40034f538dde001a7a8c6ed000d3d3e37580069e9b1ba40034f4b8d92000a7a4c6c700053d1e32e80069e8b196c0034f438cb2001a7a0c657000d3cfe32a80069e7b194c0034f3b8ca2001a79cc64f000d3cde32680069e6b192c0034f338c3a000a798c61b00053cbe30c80029e5b185c0014f2b8c2a000a794c61300053c9e30780069e4b18340034f238c16001a790c609000d3c7e30380069e3b18140034f1b8c06001a78cc601000d3c5e2ed80029e2b17640014f138bae000a788c5d500053c3e2e980029e1b17440014f0b8b9e000a784c0070b9a0012783c0070b960012782c0070b920012781c0070b8e0012780c0070b8a001277fc0070b86001277ec0030b82000277dc0030b7e000277cc0030b7a000277bc0030b76000277ac0030b720002779c0030b6e0002778c0090b6a002a777c5b100113bb62d780089dd716b40044ee98b560022773c5a700113b962c380089dc716140044ee18b06002276fc58100113b7629780089db714b40044ed98a56002276bc52900113b5622a80089da7114c0044ed188a20022767c31100093b3618780049d970c340024ec986160012763c30900093b1618380049d870c140024ec18606001275fc30100093af617f80049d770b5c0004eb985aa000275bc2d300013ad616880009d670b3c0004eb1859a0022757c2cb00113ab616480089d570b1c0044ea982aa0012753c15300093a960a880049d47053c0024ea1829a001274fc14b00093a760a480049d37051c0024e99823a000274bc11b00013a5608c80009d2702dc0024e91816a0012747c0b300093a3605880049d1702bc0024e89815a0012743c0ab00093a1605480049d07029c0024e81814a001273fc06f000139f603680009cf701ac0024e7980d2001273bc067000939d603280049ce7018c0024e7180c20012737c05f000939b602e80049cd7016c0024e69804e0002733c025000139960028023000d398e0028021000d3986002801f000d397e002801d000d3976002801b000d396e0028019000d396600080170005395e00080150005395600080130005394e000801100053946000800f0005393e000800d0005) (ReplayFast.packedGroup 6 0x1c547c4513b8a3e44ea7dbcf8f0bb93ece38787071f113f264da8fd513ea03ba7dec3e507c227228d2d1a51f7a3f247d99005174a3edc7dc8b371ff62cfc7fe8fcd16a53ee67fe8fcd1f722d5c5b68fcb170d3ef67e18bcea34b2f845ef91a51f7a2f428d2d0051742403480a8fc19f862f32802d0051f823efc5b691a51f722d627e0cb831f7e2da45af8b6117022dd44fe8b729f7f46945aa8b37234f3fe459d51a59ff23fec5a04ff99ff246948d38fbf1f82468c7d851a79f562c428d2d191163d468e56f85ff15c146866478f9f1921467e6648f9d199546764dc8cd719b20c944de519ba33626d46c7844d1b19466e6c688cd1b1d3f166f290f71bcd426e84d8e0d0aa2382a84dd09b137d46667168fa71c5d3f1e71a8fa91c6d3ee67fd8b451f7246447e38b229ff73fec8cc8fab1f8946668c88b209f572c2c7d589b3010e2c328cbccbd05fa32ea8cac22f136d464e62382611891464658c8fbb1635463e5b98b750d821afc7c6518d9a12347468f8d0f1a22340c51e8cfaa31701f403851899f1a461e7cc8f8aa30b26fc4bc876912c9460e40d8886a3033e5418e9180a2f3216c8bc518185be0b628bfc917150624428bec6290f0143864d9842d08464384828517b9b9613346e6517990be3e328bbc8d722eb248c48a5173a26a45828b8c6630bc217728b7c86f0c4a187a8b6c6e7119e20928b5cfaf1f761e7c1175169936a44c48b3c6610cc63e228b2c37b1371458e4db89b50c6e1a847a187a69eb726ec315866311023d6c7c45161907242b28afcdcb098637327b2c66122253da67b48f6522b93c9e39b8f4d1e4e3e328aec9bb22b62a144424f3b936a3cec7a286a0a2b721f44dd4f4d8e663d3439b515986fa0dcc7c551578ff61b7c3995155936a1fec39990910dba18dc7c65153937200dc1be8348a29f26dc2bb914f22a326dc88380971f15453e4db813b221145366af8d61219a22ec4dd514b8e661cdc7d78f4d1fdd3ca64dd886f1e52251c43f4f8193661f9c7c0907ca293074c0c25147937e257454289649faf0e3c7eb5145847226da8a1ce811d0a08728a0c91114ea246289fc541137d44f63fb869e9d830f4c76083d8a2770bec254513982ce13e40c4513791b2236c7c45135937a10ac4dc5133873e26f2898c9b50d463cdc897c6af1f1944b64de84470829445e4dc823d047e090c7c5836f222e2722895c1d903b63e1a752c9b9069e3f3c24884891d9a3a947c55129937a167420a51279d7e3e2a892c42b1fca448e34989b2a24327c4110511f847e04ac111511da07a3e2c01a80caa23707ac0b9859d055a09e288cc141045d445e4dc84f106e20d3a88ac1db00e1444e41a88371f11444625d84bd1f15443e4dd888314fe221279bc9b50d463cdc34f510d84f60a1451387d4a21721fc4dd5109847e08da883c22f046a3a74882c2411f15440e49382e9068d440604280c0a1ff41141ea90fd916e22f47c650fb8ea2272a87cc21d13d6088287bc507137143d60969074a1e712f4096848ca1e312f4096848ea1df1c840c58a0f030943b617984bb21d712cc50484aca1d33e6c25e812d0396055a873c2f307e60f52872c6c30d8a272a74dce9b1f15426e7058e0d213625f44dd50e38aba0ed2870c62b1375437e5fd8c10a1bb311c1228c48a1b7298435450d981da26d286bc887137542364c3908ca1ab155c11050d389a22722868c6d30d953e8e6fb8fa31bf1433e50f827aa19b357c1f48d60a19703bc4da50c98ff61ff47ea50c792c229f44b350c5937a105452084109f7702847dd89b4a18734cc6a350c19b323e846cd50bb9c2e42ea85fc9bd0722104285ec7a9136d425e84b8e20a177425c70f50a7a14e26ea85cc545143a14ea85ad0b50d4942de13e8a1b04f142d652f86a6a1671c044cd8916a16323342fe9090a15f198430f50ad882626f2855c1dd0a8142a62a98540a14f0ee451783baa14b24e448950a38df224e4850c915151a244a84fc7430e8e272a84ecdcb097e373284dce0b0abe383284cc85714c6215284bce1b1f4a3872848d0911369423e4da85fd211d42563bf877d1f11421643a9084a12726644d450918d3e29ac350508f936a1fdc332869ea11b262c4e5508b8ef61de47c4507da0fa26ca844ca430825421e7988f88a10b21cc7c4508383c609ea840c73314e21cd283fc411137941f63468a6b0d1541ee20a89bca0f31c647ed5077930a26244e55075891a28bc24750738286145c0d9507186fe1062823d047137541be2578a33096141b63bb89bea0d73e942c4506985660a0a833c31b062a3e1a832c0890c6226ea831c48909223a9425d8f8aa0830c9c8205061936e26343d2505f9f261dbc36886caa0bb26fc3b7897b12bd416e14681e304fd41667c986d10dfa1b2a82bc1d7050541561f383e31f15414e22d8546a0a31a444d9504f8ade14ea826c573131e26da822c8a72089412e4de842b082641261cd839d1f0d411e8158883208b22ac7c650438d2a26ca820c31f1f0d40fe4db856f013208ba81ec0f101e63e2a81dc9b70ae240e604e822ea06f288c3c050358a7640ce1cc83971f0d40c64db8239141608d2817c42b136540b67d787a1013215ec117502b937621fc7b68882a0530e2c1c38f86a04f26cc21a902580f60302811c9bd06423f72810c36506d63e2a80fce3d1c99)) (q (ReplayFast.packedGroup 6 0x467e8cf8ccca33b467466d4fd398fe3f4a80ecc7d2039406e63d901aa34331dc80c5017a5d6405c8d08c7523ce32128d0d1a119254bae62f92e998964b9e61a92e5983e4b8e60792e197f23ffe5f290079f862f4a807cb7923213f0e7e28fc3201e401c5cd8b771ffd3f0e7e18bc69f8b2d8c8cccb3916993fde5688ff69f8f2b3c7fb501fa03e3f1c8cc8e329f8f3f1c71d501fa03e3f148cc8e309f8b3f1c71c4fa39f4637d47e28dec9f473e8c6ff51a3a34637cc7e28deaa3473e8c6fe4ff39fe637c47e28de89fe73e8c6fd4fb59f6a466c6cb4fb5a182368a7facff5233636527fad0c11b413eae7d5919b1b213eae8608d9ca00340047d59197198d3eae8cf8cd4a00346746715009a01240048cb8cc4a003467c6695009a33a3382805d00b2012465c6615009a33e3342805d19d19bd404e809900b232e3302805d19f199d404e8ce8cdc9fa73f4c80991e71919404e8d08c9aa03b407480991e71915404e8d08c98a037406c80991e71911404e8d08c96a033406480991e7190d404e8d08c94a02340448099003173e402a808cfc3179546468c89011201240045ce51919f862f227fbcff723223eac7fa8fb51fe6468a96fc5e7007626ca96ec8df0daa1dbc92852db9b063f946c04ff1919a11344da51178482445a893cf9513720d3c7e7912705b145b64dc89b30072030c060834513d245628b8d1ad22263e242fc9170a1f722a445290fb20893fbe7d782fd1fde45b47f851b18a9e15842ae91b0a20f441c4db5035937e15b481a51159f22026488a52d9851604c411051e39abe35848a691e2a5af059c8d452d59f22188430f5183937622bc8c152d3937a0e5422191c2a5a33e4403c8070a59f26f421191c6a59b25e44bf897b23aa1242965cf9308be049c08f52c99f22026403851c592f247128b7cf9122dd4b1e7c8866122dd448611f812b2242447a962cf8f22e1452601b9148a1a33e4c86852c39f22027403852c19f22445287ac4bd21e944264db813722114afe7d088b111a94af67c8807b070a01c295dcf9302da04fc08f50939f52424a95cc8cd217d4ade7c890aea16342c44da52b5a3560b02959c28d20ad4ac63a781cb16ea2dcc35b86b523d6042c4d952af87b228cc1ed518b9f22026c1c281e123154ab61ee89f507ad4aae4d9868f14ca410a954c27b142209fa7d3c4291f4e13dc2c685a89d8b3b14766848ca54f3e6c25e8139036a04b40ab52a5831227fc0c552a390023ea449d88cb13514a864df8543148e14fa94fcf9901714a762a189bea53714ec4df52998a8a26fa94bc7a7136d4a567cf8808a5270ed44dd52919f2a2052947cfa513294a367d385a8a51703144d95289883626f2943c41913794a1620b89bca5071a344d952818d1626ca93fcf990cbd49f644289baa4f722044dd52799f2a0b627f6cfbb1fd949de44189baa4eb3e5c30852739f26047a938c3b3137549be1db89baa4db0ee44dd526b877a26ea934cfa108ad499e1dd89baa4cb3e440385263819226ca930c0c11365497e06189b2a4bb031c4d9525b868e26e292ccf8f0051495e1a289b8a4ab3e7418952539f36055a928cf930d95493e11989b6a49b08d44db524b846226da924c237136d491e1a789b8a48b0d344dc5243869226e2920cfa7134948fe4b089bea47b25944df523b92ba26fa91cc967137d48de4b189bea46b257c4df523381ce26d2918c0e5136948be29e89bea45b1a944da522b9f22187a914c6a91369489e34f89b4a44b1a9c4da52238d4226d2910c6a31369469e7d485b2a43f130426289c89f7f1b7c4db5003a0063efc5be8b7f16ea2dcc7e6921f1f7e2df47e68b7316ea2dfc35a8b6116ca2d3c59b91a6a43f26cc07c8b5f16ca2d3c59b91a69f7f3efc90f92211f7e2cdc8d38b5116723fdc8c88fab1fea3ed48d18ff3159e278456852219f7e2d2c5a78b37234d487e5a48b4f166e469a90ec1d724370ab41425219936a0aec02580e4a42f2fd43a48bf6a42b0dfc82a83bea42711947c350739cf639bc839521181d626d2907c8b11172272a906ce791f15468e8d18ae2a137426c708520ba136383a7dfcfbf16d53eae7d58b0ea323464458e520982c605ac7eb5207937200dc73d8348a40b090411f89b91f160b9488b834ea4070c841928939121d48064db809f057646528ffc1e123e947f610f8a05044547ee21589b8a3f304bc7548220a3ef343c1b68d10a3eb3e441c5918aa3e7311c3d98c48a3e3357c4568d60a3df39b47c551ed93720d1c7628348a3d71d5c0e98f8d23d33e747c551e7990646ac64051e598aa315c6238c491876289461951e39166272a8f0c7a5136d477e20889bca3bb0d2c4dc51db93720d3c4ef834aa3b30ba41da4fd9a05e3f628ebd0490a8d475617489baa3a7248c8bf51d1937641548e7c9bb06fe108c1de51cd8b320a128e5c1410fe226da8e4c97512de272a8e3c37f082d47164bd897f13760ba424451c3882e28dc20851c1927246fe889890ea37b0ba42ae8488a37722a445289caa09f413c4df51b985ca12ec24651b7936603244ef80c4a36b26dc04f91b38aee46528d8c96310d226ea8d7c9b7047a08da830c9b70c8641828d6c6fd0e063e228d5c2b1057226dc3ff89b4a3530a4413d4fb1852209ec7e5c1f903ee3e1a7fec6430d3d42e685c89be9ff7059c13d4fb98e26) (q (ReplayFast.packedGroup 6 0x3d1e7a38f3f24ed513e098848ea89b24d48494f41a1ae3d04885544b85f212a2a24c2a5056e503aa23c32d06523e1aa22c1eb03da3e1aa21c2a504f951060ef81e11f0d50fe049929ea87b21445408852a8770a440ad827ca8732fd43a78bf6a82336fc84e93251b863744a08543799564d3c656540f8972503aa1ac6cd24a141864c6864320c23d3c94b5433a46e2a3491f54218f565082a18cff108862144a17c5fd13694196832862d24c150b65ba8b732857042c0888f8aa85349447c4542785f243aaa11d423136950967c69045103e228aa11c2b3246150863d889caa83f355c6b5541d80e6499278fcf031dfe3c7c7934f1982e209e2790cf211e32488aa0dc9bd085642b4191831d1f95506676c89c8a82f109c8565415923e24944e554139b6e370c6e85411a5ea466c84b92f7202a42ec801540f896e2722a06c7af1f19502e15a89c8a8130ab44da5407937a4a1451c90aca80b1bcc37b8f88a807309461d5401a7fa2a049ffc5f51272214a9fec5f5127221429fdc7af252d4fe625b851109614fde3d7863b252d4fd64da88c9136a190c2fe9226a7e7188c91553f184f2283c13f53efa45229a491053ed936a1ab431c922ca7d7154c91753e98c7e48aa9f3c9b30c5a1f9494153e58e2246a29f1c289054209fa9f0c7dd27894f7e7cb81d30ebd4f764db8577028648029edc9b5055a48c29ecc86310c2272a870d3b307a540be817842b0d5a43829ebc931123a24629eac9b909f200e492d53d3a49e281c92653d19f124ed47db53cf91c23f447dc8fb69eeb3dd47bb89caa79b07bc9b353cb9f76026c91353c985fa227c1e94f779eee3de448953c78fb24f1637a87d4a78726cc019811124bd4f060c48a01031d4efe4dd82e707c649aa9dec17302ea3f5a9ddc977137e15440ee913ea77318dc35686aaa76f26dc11f813727194ed638487051f114ece7dd809f244d4ec640b881d25214ebe49987470e6d4eb61558284a75721344288f671e4d4ea622f845d1f0d4e8e7c3912b27454e9e4728475137d4e9646b856d21714d961c99364a74704940ac9272a7431c2c9cfc939121d4e769218a2d24894e6e4db8241012e493a9ccc7d9272f1c043ea5395837e070c82a53938c664b529c8c97924693eb67d689b2a71f06e401b92a4a71b26dc92489f922894e2e38089231235484e2319212a20326cc14c9100a7130a9c15e89c8a70f04c428282e9237a2934243538585ba49e29c1c02d02ba49629c0c2f924f13a56096818c9d2f3a5c74a929aa6ff1fcc4db537d93660a6403c9260a6f726e40189368a6f306d40dc9054a6ef04f4939537588e611c47c353738a0a04c49b8c185141a061a9b7c1b503723e2a9b6c08525254dae221841ca6d326e4174850524b547664dd855f137640a421191d8a6cf0aac148815b05094d9604e807925814d8e01b81b90315474e38091d2a6c30a649afc125030d4d764df897711ae48d29adc66b24554d6619783311f0d4d5e46e88df1f114d5646e935390424a429a8c1e7024a086a9a7c2eb13714d366b58d6d219a354c9a5cd351a7d4d261b689b8a4c726cc93189ed24bd3eae6d48d851f554d1e6b18d74a68b34ec6aa53439a76353a9a0cd151a554cfe6758cfea33f33ac68251a1a342467a99ecc4d18c13d6e6268c66a5c74b8461b52eb984230da80bcc2118793ffe7ff8c109f873f0c5f6501397aa2fb280ccfc317cd4bbe5ea8be6a5e74bc49798d64a5e34bb49788d50a5db4bb49778d3ca5db479c9768d2ca3cf465c8f38d16a32f46748cb8d00a33b467480c9013202e32ca8ced19d19d94066974901925d631e2974d2e725d2318a973d2e525ce313a972d2e125ca30e2970d2e125c6308a970cfff25c2304a8b4cf071e0a3cec4da91310cc245a47af8f5a9fff401c7ff8bfca00f3f0c8038be89f87403c7e18bd6a67739447278f8f009a419c01453399f2201ec0f68070a3130df442e886506e646228f5c74f039647aa857c8750c463e443b8863f215d4cde40185eca66b233c2f55333927e1b92998c99f0ec14cbe16282c2a65b113c08b509b889e01628ccc44f06693f162bf84029ff316942005005a00a3fe28c8d00516ca46447e28b7aa01f4014807919916cd3e8e7d1909aa5f33e8c97c52f5a5ea4be2995cdc91bad4ca66e38dd6a64f37246ea53259b8e3752991cdaf1b794c866d78dbaa63f35f47da531d9ab635c298dcd5d1add4c666ad8d6ea62f34cc6a453159a163482989cd0d1a414c466858d22a61f3434691530da00233da7e9cc6d1fa54c2e6378fd2a613311462c530798863162982cc4518b54c0e60c8c2ca603306c61751a5a34a302297fd1a5180d3fe65b2900ea00b40147fc8b3ca00b2ce45a8501f9c4a407a801ce23203d40367128e28a02b388c71452fda5fa2fc27e0d2fd17dd469697e91a517e540468088bd8a5fb4bf47e09015201a400c8028ba2a5fb40445ee52fba0222f6a80fce27203d425e70c9096a137382484d52f99c0e426a905ce0524154bde701920a9f47378c7d152f59bc23e8a8d1cddf2345466e6ee91a29fe7376c7f94fb59b163ed27facd891fe943066c390c12336364a860d0c11b3d4bce6a692f19a724bbe69492ed9a26479e67e9197a33a33a2800ccb92001402665b9008a01732d4805519f9962404a8ced017233a467c6579197197d) (ReplayFast.packedGroup 6 0x39c40c5557f825a12f4249557d9faa3a0c9185087aaf239b47608f8a9e2f3c5c7b19086aaf733ec68d8ce7267d55e64da80f1012a4842abbd2611d12497aa4ac59d292952263f79488aaeb2fd45fb81cb03a63e2aab9c44b2ae3027c1e9512f8d5a44baab7c9b905d213cc92d556d830e3a840c4556b936a48845339224aad326e41719246aacf17f4910556581ea03dc4e45563826a49caab0cecf1f154f1e3fb93c6a9a736fc99292f5212e3fdc6e18dd123364bdc85d899d29a5557e25d955d85ca121aaadce8f1d120862aacc1312aaf00c4aaac165030d554e105820509115546802900f29862d7aaa7d0491f57153ca46531f937a40a4a0b5411a3561fc4924527193760214938855d147e4a4a7ffcf9b1f1952d64dd897b296940664dd94b324f551e6a6b8be3136651e45a5901921be53347ff4ff79fee504296dd2db263d5366a6c92db1f553fce7fb8ff2a1834b6c86052fba9ae4bea8d0d43723414676a6b94371f8e4674682500ba86e402a973d4d71f8e4b9c6335009a86e4022986d43726193f06a6b8fc0a023535c8084fc39f8e535c7e152fda9ae4bf2976cfc7286e535c9768d4ea32f535ca1b8fc7232d4b8ea6b8fc725c54b96a6b8fc725c94bc67e3943729ae4bc28f3cfc729ae50dc8f38d2aaa9b3f1ca6b9018a5d3535c7e392e8aa973f1ca6b92e718c15526a6b8fc71ffd401ea6b8fc7200d403ea6b8fc7201d4016a6b8fc720094b86a6b8fc725c230f2981d2ff26054c0697f9300a5eb3fdc97a4fa39fee3e8a97ccff725f1468e7fb91a2a3373fdc8cd5323a9b24c8a990d4d926413fd696d8ff49f6b4b6c6bf8fb4aa8f53646d55545a9b236b2aa1c6670cd23e22aa0c5750a26112415f8591234d54fe33386691fa154f60a09272aa770ab4959553989ba43dc85055379f0e3f5ca9ac2f907a554ce3ed951aaa63061c739818caa5f05b40b78f86a51726cc215928aaa5b198c3878fb6aa5705cc0ba8f86aa531c448e0551d8bc2178c27a951caa4f437462a5525923a24844e555238f761ee47c65521887e41faa8fc2912a3b059c0c3551b8fee1c2c3ea551990da21bc7c44ec7aa123b1c7c5551780720a649b9551593760dfc82a90a6aa27343c8c48d10aa2326cc215802f24c1543e4dc802f273954368d587fb2499542e623825f189154261f683f51391541e2d1899b2551541618e83231f0d49c64dd80850aba49c2a81c9bf0eee263491d55018eee26da9ffc9391e3e4ffa8e3c9bd084e471aa7fc28d255142ae4df8571215553f60b091a8a9f7266c9d051c3a38626f2a7ccb750d6a2dca7e6c9bb1a6e43347e654f7936e15dc0a1924aa9eb26f42ce9022a9e74d5c7c4881911e953c61558280a9df0ab413f54ed86ce0da44e4525d9366497c4f5925ca9d701fc1208222a9d304c4a745101936600e421a9100a8ab1574a2a54e9807214140c854e78ed21db44db81f105560a0aa72cce519dd41c64de842720e1538e84b92f72176534aa70c5a30b32451aa6fc28d0b324aa2a6ec9bd0642536e2159089a11241ea8d2c12504454bfea6b92ff234a51ac5f151a59f824692a6ccda5274e369aa6bcb9702662e627fbc9391bdd3f1e4dc8fc7007e3fda96dd2db13715356a4d89b2a9a738ac80f543b856650eaa5fc165297d53460b394cf8a2a13baa66d21717a1532e0988186a9931b743a7873a9e5b0594a5e4f319e623cb491354c78a42145c4894e95836a3a529dfd46d277e3e2aa62c2f307c64ab2a61cb7501f22dcaa60c2fb087e0f729fbd3f7136d52fe02694bd805a496278ecf1d1e4a488aa0bd417137952ee4df898d28654fee4db863727f552e635886b3139552de4da86ad0c6e48a2a5ac9bb269e18b488554b394ca435aa58cf6f1ed649ea898c9b51f1a17cc89854af927217f47d993aaa95b26d43568637245952ae015804324b152a628b84eea94f18f495b54a582e2528e15990b6a94326cc35887e120855276170949ca93f24e42fe884ca93b0bdc93c549ba93610dc4dc549b918626eaa4cc03124b1525e4da864321215076048941ca92b0a440b3827ca9271d0436e873ca9231d0436e8fdaa91f3ebc7ed548d8ade151a7a1c09926713c661558f18a8af0a34a2b4f399e723d0c911544d93125132a45c7411f1952263a18736a8fb42746e8516386460c74a225481879643aaa2bc9bd28ae4a14a40940725524f94856827b22c639a40b089b9063a4d947c34f3586fa495aa2ac08528a93cf679e8f352445458e49c8ff1136e110ca1889b51e3e17f442693ab0e663e648b1947d1f5e0bf42bc84ad00664442a43cdc11b9d521609c84bd20dd520e62387b5189152064de9457215a51ec4dc547f8a0246462ac928c9f9b34fc6a98d66a00b40147e69190a8fb3c1c4da863722aa488c35b925ea8f70c8c18e9440a8f33f1c01d8ff6a8ef33bc681547597ea1d6c5fb547382b6519aa38c7e51fc551be486890724694a2e9458e7124c151b64dd808107ce429aa35cbf5037a2fdaa34cd5f07f23582a33cf8b26de00cc9e054658aee0bec1e98a4907bd518e2bd856f286551862568a310961517e5fa875717ed51762bc856d2865516e60e8c24a8b340445f58bff18022fd45fb92ef02ee4ac47e39004a8af26f421589b8a8ab04c410d54538a9e151aa28c5fb1fa13cfe62387b7189143f66af90fd1ac1)))) (q (q (ReplayFast.packedGroup 6 0x5b06388828b04f55afe4db823f02765622b5ec76f0ee23e22a00cf1f28015aee4d980f12bf95ae6b3a923aad6f027c22183d2a57f1af495f52fd98e60a746385323a6464bf4b5a8beaa5fb4bf460156b597ea2fdc50b8be2ad67349cb3a8d24ad634d5ca1456af8516059c90e56ad8d6e1ae47c64eaf84363abc10e4f4b936619944da4f2f9e5e3d2c7c456ab8ac214c491e56a983b211bca9e56a7943208629bfd1ab050a42dc0eb937ead4b26cc1469576a04b26cc8128f86ad470bbc93c56a18cd619b47c4569f837606dc4e4569d91ae42544b4569b8c4a48aab4cd5d321594a7e0a084acabff3e2c88280832bf357dcafc95ff253d5a5e48c8a73121d5a562ce817105095a4e4da84431cd95a4689d851f05f62934255568f9372108c1748fceacd726f41bf843f2cd55a365e8901317fe3004a358be325dd5a2e14890cea85f46ac156942f0e6d433e867827cad1349dcb43cfe51371511e4de8447288e4312b35c9bd062e59aab42c28b288209eab41c12b03960632b40cfb30e654eb60eb93aca72f266c3f98665272d59fe4cd8fb90fe659f633287d4acf7359c6b491f11a964d0ab3cc33f06c5598eb318fb6acef26d43f686b1245159d61ca89bcace7206c80c52c59dee4b12b38d1132b6d59be21489c8acdb0a3413d566b88464a22af6d5192bd9525e4da88c9292d59a611089f10445599e0e081c520a94b168d692c4accb311c12d8c48a4cf26ec93389f124d5598e01f89b8a60b25dcb2e529d937e153c94e5309a6124c146238c49187e30cc5128c30acc30a340f18284acbf15844bb95bcacbb26fc91a8a7b2471402e335866d1fa1551609492baa3df26d47eb84431d8247ba739c48d031a061c73991109f6b3ed4aa253219f6a4c8280dd01b20153f067e08c02a6474bf46025545aa8a4c8a800d5451b7140268049437200233e2b2dd00919e959668048cf29feb35ec7fa51e3a19a26ec87e87550ea2478aa79c97729e558d689b9634abdb3becaf656579dfa2384889934f252150fe731943eaa671994a995459966e535ca2c56558b3a0a340b893aca74b4e9c9d251d992f64762b29c43f1379527619483872939567e434959eaca30e444de536d937615749b65093926e424aa74c29929d152c64de843f062e4a1a830d061136d50c621f9430a8372884a0d53e58e164f929e4c57927914f362cc93cca6ab21cc9aa535b8ed6189c9ad54bd809652f2869c5f721a556c642e915910ca3ffa8afcdcb1b9a457cad854b383da0e4c961544d918e51327b5cf6b13763dbca5994b0a8ff10cca3f518188ba0e3c17c91809d7f3afc76684aaa73b4e744dc5013a5f6404aa19d433137d593e4da809324215856b0a89b6ac9b25ec91b564b931a48dab24cedb1391591e236846f1f0d59163b69234ac872634818564192ee26fab1fc7f10eee4f82b1ecd791fe941764df88e320b958ee2fe8732ac7305bcb1bc04f24b158d67c48fb30dbe1d94b1256339fa248eab18c4fd096e1242b15d62b137d58be46b8977247158b63f893aaac5721a44bd8769297558a636f9624a5bf4b7c92d562790d226fab12c6d524a1588e1b49246aa5b17dca965621a9da491ab0fd4b924415866b0c949eac3b26fc2cc913ea56f189495b561ba86626fab0cc821295d585e3a28738ac2b0ab48185613a3564fc2a1ac6db286952360f7948cab3f25ec3b4959eac23119c2348f86ac1f177c7db560d936a0ab42239210ac1726d490889e521b1582689b9140a5b74b6c990560799ce33baa5ec15d29795816af591651391580e803954921be51ac5f15601936a48444f390caabff3a04742821eabfb26cc03f91b6a183359caa3d5471aee4302afdd5e91a314f4e9e989b6abf33a34749821eabef3a24747821eabeb398c72d89b7055a441a891c9b320a22974891548b8e8a522aaf9c7f30fa957c63ba87731f1157be7318e6116ea2dcca1680ff136653e44da5241930249028b2cd0f22ca3442af6d13710324a42af5cd111a1e0ddc4dc55e99a1e28f46885347a68e536294ec9bf245e291494e55e78bfa2142af2c59b1379578e0c789e30319578621189baabbf03e435f89b2abbb12f409d9460abb71d9c32093f2abb326d41569210abaf05840b28f86abab3ecc48755d3864a26e2ae8d40f0212043c88855cf9d963e2a745c21b1d160882ae6c9b7186247ccae5cc3b18a155464d98b4b2aa1504eaa29412ab933a4495755c7806657160dc8190a127200484955c384963e2aa1fd03d287d441611f9104ab830e242a98546ab7f1d0436e873aab7b26fc2b781dd254156ee017925aa43f03d407b921f2079479662b91e5186230ea85ad0b5136956e692c8f86ab6f17ec37b95b58bc23edaad9d4831e7e3e32ad8c4c71391434e37b92c4a23326dc2bb9118a2f7372c6e6917b21a5548e6239523189156be1488188ab5b26e48ee8a2b248556ae0e681d1139156a604d9264a40f47b49038f8aab4f55146db526d945649b2ad2c62b1f19568e28b84b0ab431ddcacfc98d12d1567617e92acab371894accc8191f11565e0c695311d3556564dd926b13da49baac9c09f07b13eb60438facab233e5cac7c3f31f155636094821aab1704a4939849b091d3d3e7a78738ab1326dc92489f3249d561e14c821aab0746ac3f89583136d561601a8f8aab07027c8ca55819cee) (ReplayFast.packedGroup 6 0x774b54954eafd725dc46b89b91336135c271893d250600fc92d84230852107c885910f103223c4bf58969131a413444488910a26503c24d89b7047a0774ac4908eaff3145428b85130e165fc40f2877d0eee1dfc88989b72ff2526c4608fcf24b600fc82194110eee26dc385899b11ae25dc48d9239123a26244c294b92fe550468798ec5091a3e2c882849709363e64ac494112fea26d2bfcc9b9250600fc92d84230852107c4cd893d03ca1df43bb877f22265fbc2469419092e126c14b91af1d560642bfbc99b09c25fc2bfac8c92c315fcebba89b4afe31c2ca8d87d5136a1fc4b5789b6afdf235c4bb891b11e2442abf6c54f03ca1ddc4db910504420a5c14d97ed2e464122bf6c547251215ac2b28ed113915fae4cd877d0efe444c7dc891aafc326e4bf09246af07491ca4d89b927aa5e0c8ee57e98262153c249522da25e436e86d922cafcf23242fc884caf33137c2709798afcb010492c57e38fee17dcb4057e1a9365e0abefc44720fd5886b379620a81b1eb4a06533b80624ceabeed49b24b55f6e0189704afb304c42a78488afaf0aa407d964eafab2324a4f51e7888642fa9f6c9b50cca23249f691309e173e24aa185fb1e164f42a0cc48d28323b7e2448edf09194f564dc842b27a9465ebce96b3166e465c9a097a723cd538ebd292f929c55f4e86e8c30afa317c43ab9710af9f314c60e92eaaf9b17f479b93aaaf97095c4e457c98bfa24e439b4f5b9eb6406abe3cfaf0e655f1601c97beaf8743dc48857c1937e25e4b2257bf824e5ef62828186add304a4b7457bba46e2a2cb5c4ecf9d9e3aa47c557b98fe61d8c9cc57b79d2239e4ae757b5a0424e72bd9c9b702864e32bd8c48109064a4abd7cea704455eb609a812124e55eae4dc850524ad5ea609896e8aa0315b42bb9501137d5e9eaf48cfaaf4b384c2bc8e14a6035e7460b9300a3cb31048f256679f5e15e4a305395a72a599c7de57a384be096c7c557a1937a574c83f8443136a45cc33289b2a53b078c94e4f0b9e1a3c2c4dc96630a0a4772bcfc12726ed5e7660581e51819549e4db8c33187e549abcdc9bd085642b2bccc9bf03c64a72bcbcef50bf65db2bafc9bf2ebe4a6abcac491140a1232bc9d10523f94b5e2ce92d6af2339dc7c5578fa2924412a29c57128a556b601b836b2b595e3622189b4af17168c2cc9238af13569c6e155bb886a56eabc3c167051654c4bbfd1212efd5e1699e91a0a67302741c29338af0700fc9415781a6864d1abbfd1051f16020c111577d87b627e41ee577b85d2121abbccb372aea57bcb015777855a4fc2bb9c1312ee55dd62ce96aeaee70a64a755771937a4a1c51d9284a4e310d49384f198b3a3c62bb7c9bd088e41eabb6d113287948062b89200abc359d443495e1250d5daea8c89baaed32cdc4da8b5f29f2401aaa8d1052289403e59b900f2aa15d9e6138c3b2dbd5d962fe88c910b15b3604f96ccaec75964683544f89ea513abb0cf87013a0f4aa29c4610b2a0e44a29575f949e44fabaed02104aa53b2807d00f200a53e45b056fb887e5beabadc1712759566e4dd90192b36443abacc5992cd94aee9ba92baaeaf1c4c9284e6b8516078c7fd4e719ce239e48ee4e6f9cde39ac8ee5755827608ea938c9bb05d249c2ba9c2e523722814248566f883e59baaaac02d2aa93ffe1f988b71ffd5c864da82ad2e415d467c582e720c555c62bb9570aae70bec2bb9572ae9f0f9c04a92aeae9b45247c5574b9a1e45646885749a036314463257479a1e56c4688574587023e1aba1c1e30b3209eaba0c3d3147e0f5282bc28b20ad5c6eb8d923aae7f3f34aa3573da0aa53141ec80951f155cee1ae835923b95ce6156973783ae0a0ab9ac5ff06b62132b99c12d097a121ab98c42326d15cbe145813125b254c40c68e8b1d4e5cb6888955d1f155cae0938488ae534a4c746926aae4f1b743a78734ae4b26ec316971cae470504965501ba5fa406a8d0d2fd2341407697e901ca6174bf49854fd3a5fa3f4a8cbd2fd232d479e97e91e6ae4326d4221837f013e4abc7369054ae3f15740988487149a1222b8ec9bb12f6442ab8dca7924715c664b594b8ae2f44640f589b6ae273e1c0939712ae2b15dc04b83d69fff3ffc7c55713a752444483a57118e161fdc39b570f85da49e2b86c9391f66246ab85c7970f3a48b2b84c9bd13720e242119160ae0f0aac13c570580964962b81c9b52e03027caec52dd8dbe4b72aeac9392ba93a1e1ee8e8707a55bfe2b6857924795bf67eb8f8726b24e02b7dc42306fe1072b7cc28b27595bde4df897b10d248fab7ac1310516510403e821aade719943ed87d4ade33bf477c85fd2d01589646d9624addf04bc25e848eaddb47c46a5545b98aa47948f9945aadd7153c2b6839103c6151ab74c55d04355b9e26484cb1f15585e2fa9616adcb2fd43ae8bf6adc717f43fb8f4cadc3343c4328d10adbf437462853f5a7ea1fec4da56dd8a964a327dfd1ab285e3efc7ed56db8bea1d1439b55a5ab4a26eab6ccf9d1f195b5e3b693c6abef57dcafe56d580fe032a74ec9b7055a493474e9194ada73a7c25956d1847e0882b67cfbb249d411e31f9226ab4b569482356739376229cb3956cd855a4652b65cef51df21bcc36986df2d615b26747924cabeb024cafa56c7848608f44e456c581265802b61cfaf249d)) (q (ReplayFast.packedGroup 6 0x445c7e384e309c23df44da8fdf2f325bf44dc52f38276494ab7ec1e528de137c26b84e309ca138449e81e1216e077ca5291ab2dfa526497985ff0e6d445e0988eae9efb3df44dc964909c221b44378fc709ae137c272828b26fe077c0f0893d222e137c26b84e309ca1384a5451178bfa3ecc39b92f32df93df6b248eb11f8e079426b84df02623abc27284e105164dfc0ef81e128de5bf428b97c913724bce14581312ab200c4a6bc74903213f1ebcc84e509c20a2c13d543786fe408a775cfd720fd3b0e2fe88c91e6e5862beed7dd20a15486b3a95209d9f1f844e54eb19d6226f2963cfbb258d5f9601597e49d63137c27096eaa9b315848154ee38bfa455a8fcc85314c2215a886c85d1f193fde4dc966f1392491c768841ca8870a1ca2152fd937200c492c835723b93e9e9a396b32fe3433469a57f996e657bc7388f8aaef317ecb31564989c2137c94e89bea5ef4bdc85d4ed3a4b647747699648af33135c26f979902623abc271977909c219944da8fdf2a7e266cbfc923523cf479c4de57f98f9e5de2757c56112ee1222bbcd7790fb65e643b68eaeaef35e644cd9779051604c4bfc84d709ca138476e818d0fba5fc2bfcc9b92ef25e64bfc886d10de3ee44cd84e509c23e9c97e8ff69f4f26e4bbc97992ff221a4436886f2cea266c09884d709c613942708fa70ab6155c88687dd031a144c7668eab050944367dc899b09ca13848864fa7937226f426f84d709c6139427084931f4e47e41108e8b1dc653643ee818d2a623ac47678f8b1d9a3b0c7768eeb07b9536627097f09fd317fc7f452fd8fba1f549bf92d313693fde09884df09ae26f42728187006207840ef96fcaef35e64bfc886d212a1df44378fb902625de488995b6aef30a2c26b84e5030e444c2fd9662af3b5e74bbc57a5af4a40047fb5603af3a2cdcb0156b3ad662cdcbce92fd29b250dc7e394d725e635d2a69d7a529a551e659b979d28f14d06b599340a33b5e7459b92fd23394b9e59b979d25cd4c5eb599316a1875acc8614fc3966e3f0a976d6b3166e5e7497e92eca5c72cdcbce92e2a5cb2cdcbce92e4a5e35accbce8b3725fa4bc2aa6cb372a994ba659b979d25d1552e59b979d2a95552659b979d2a91401e59b9006a00b2cdc80250dfaf3a437a970d79d166e4b82981d79d26054bfebce92ff183230ba84bd7a5212d42eebd290baad535acc69757efaf3a305a902d79d18294136b598d309d9b26f4b3789c908764a22bfcc50d137a04c426b84e52ff20a743ee8187137200c476697990262135c27297f9053a1f740c389b9007e1dfc82689051fa217ec9e7504d89ca135cbcc899b053a04c43ee81e50eee1df43bf87bf136e41342b0855b0a9e155c2ae8187137200c426f92390afa444caa79799133604c426b84e3240a138c27284e1127a3eb4bf7949b2d523f5c85652058446144c9024ecd9d9a4604a204ecdaf3204c426b84e5030e26e401895311336137c76688d7091a39cc24d92cb2dfa3f5ca29c09100ea4992766cf5d09263a2c888554f891a553c73957839f5e1cea826c4df09ae138c49e84890926088410d938b1f5a0ebca4d91132fdd5fe64de97991d5e5fe4bcc813109be135c27184e503ca1ddc4db904d1f5a5e0c76697830aae15742ad85610e1641347d681e52f321ddc4db94530efe1df488984e327aa26e44cd813109ae139449e88d7123648e447890191efa0a2c1118f0b047a4aac88b8fa92fe5445ebcc8777136e079427189b909ae59bc9238fcf222e0a2c8fe4ecd891a15dc2ab855b13720a2c111920508823b3401b91dd1cf60642757c99b09c25fc27aec5610a9e48d2766c241137244147678ecd1d8647741ea83dd0062089c9398fd6a717491c7e78ecd2209481611e89b92cde3f3c9025783a09a3eb40f281310516086a826c1e52f321ddc4db94530efe1df488984e327aa266c09884df09ae139482684e309ae5e0c0f297990eee26dca29877f0efa444c4cd813109be1394270893d11ae25dc9c592390afa3d74bc189b713721464bcf93632fd63abc2498ecd220a4f4c110914305363e2c26797f69ebb3d742ae84931d9a5e1a7aed79911ae24f43bf877d2226266c385891b11e225dc27184d72f060d643bb89b727aa26e47ae901929363df492d803f20863d14bf98f850ff24eac2fe97751369413624684890ac21c2c289904d052e4a0c7e885fb2b6e5fb2941c297136e26e449e9239123615f4785928329363f3caa79110a09b0794bcc8777136e138c26b84e509c25c8c75757edacc6061aaa7c49b27353c2e01f8729030d5fce48e89210eee26dca5c97f29d5f156c2ab97f6afd70a5c0db818cafef26e44e4966f0876496c0188fd725113d764bb899b25065fbc8858f5d1e1a4252bfcc9bd2ff218ac7d697992fee1ddc4db81e50262137c26b84e3127a5fac75785171e16123476f954f048208f4bf6554f8516088a785c70b0efa1dfc889899b11ae25dc91c891b1312261449088f126aa425478597970bf621749ec87eb1e4d3abe0f2854f2fd208747578ee304825fb64dc8513222259bc7e757eb89be135c27184e509c2533abfcd799133604c426f84d709c61394270893d13724f54bc197f909c6135cbc193d513725e644cd813109be139427097d92fd2235c4bb8ecd2fd6526c7e7925b00625fb44b4898d136e) (q (ReplayFast.packedGroup 6 0x1c449d3891721ee243c41b883502b626fc0eb828b13724d7498289772d7a04c48c093a908f223c47c8809d2dea4b6480c9529232a0f5c1f9978f1f7d631609893a9315a121c04e92c330b7082c92755fbabf6616aa60c9b913663abcc5e89bd03ae15dc1459739050626d477782ab054217f4a6098a5318a4c1488792fd1fae433c2c78131230254c476e8f87013a4b0c03a91110926155c10589c9249e10ec25397609cdf10ec1ee52fd937224f419192fd006249648ee8e6f1fce3b6c84d85250a45530675789b3137a26e4c5e910f29820a2caac89b8a983530498281313159530622f828b0aee075c25184a105063bbc4dc813123024ea476e9761013a10ec867924f0b1e5b1aac7c9b92b1e339c4dc8bd10a1e0d64af4835d298260fc68c966f233e0fc4c32558f99f6340cc2d510f8a0a26e2c5ec93d137a075c2bb83910b325ddc4da98bd0e2205940ad8505315217f49d2890f240620d481d854727024fc48e195d7235610fc7c8809d25865a04c06820b2d8540ee2cc839103ae15dc145893d0942128c9ba98c32736027496191f5207660041eb924f1f5a50bc11f8205221e4524ac758bd8b320a2c8674eaf93660a2c4dc893d136e26f475789b7127a0e442cc850531524e94c5e871102ca056c0b0890f106a574cc61938123ce470c7c3843f1f226032757c9bf260a04c42829859230262b4757848d315643ccb2e849911c26314388815b02c2575c7eb8f91318e0d7cc5958c7b18e110cc0658c787a6558404d9149136a1fecbe458c58a0a04c4246849b093212242ad90f330b24604a2098ab05160a0ca9895e331623bbcab08eab08765062c61c59907224dd47c891e73183470cc5fc43f301962f62cc81e3051609eac5dd505270162e65a489b317a2437cb019439231d62de0b09722aec33f5cbb058b586ca55a2c59c9b9062e3f5cc289560b16346047eb98afa8823f1ac56d3a7092a59742b08486b157127c24b9794a60b26fc46b9304b153116cbec58a7812a0fe41ea58a5824a54f2c51c5052e5d62868f58bf6b13f1414bf4589d812e08eac4dc1c729d9623eae9988eb1333464b545897937e25ec3b89234b12b00e4ad754db862e536ac49cf9b2d594b5631a92d4b123574c87b988fb05226f2c46c36f2d8d48560429214b11755944da588993720c6c97e55d3aba626f2c43cd3f1aa562166af8d611e8a0fdc1f795aab107026c1e958818eea450ac3fca19249560eec1d8dccb0fb110c8e1587b824a6182c3cd0df184d61de7609104b0eb0e4caeb58738fee58eac38c1d725b161be86f92eab0db5f3c62890df2a1655d2c35cd5f1ac251a47ff50bb8886470a7bec6371ef9482e90590baa6834cfcba39340b0b72f44c2d8d189fff22f47ff586986fe4a1abe3d7c7249d616e6878d112af60dcc42e932f30b5619e68c96a91a7d3b7676b8edd03196196aba985bb0b64682c31ceef1dba3aacb3758618516056caf1585faf4661767ce95b2b0b7613499e532f97ea2fdcaba8f999f323d3abe7cc272f9d4ad695a932f0a4d61661459558af9f30c4ae68c3b2f9d615e4bb8968b0ab319480d585380ea4992ab0c3dd1d0e5582c28c9b9006e0dac8ee584f813e3a72c26cb49136626d45af94f925c5612e01b8ed2a9c7466ca715849820a2722c1fd83f1371611e0eb855704864b62c22c2f524f1610e2b18549227d58864dc83172c415b7614d96dcb0830664142583fa48e278c92252e9a5d24682c1ec09b24615fee14581e32ff560ee26984d51f155d0e1459742afe304c47395089a11226f2ac1d1ab0fe2560c4db8a19013e492ab3dcd411aa659ecbf88d66b0733ac44d989b909c25372c1bc0952c1560d6b508f890bf23edac19c09f246160c6146921cb05f26f44dc9829005e412a761c9b51d8617f44649046b05b4cfc9a0582b872210ac9b55829937210ac92d5645937e25ecb225827a0f64314b445825885641eac11ca6f0e6d58667e89146b04326d42fe8a6b119260843309618b04318e491156d793365b5aa53d08b294d4a0ec008a4325055aceb5992f11a9647c49a3581fad9a26dac0ec96d2c35606e68793d91a21606684a951ab02f179435792aab02b604c7c453978eee4e5ac09cf8f22e160463bc92518dbe4942b38cef32ce15ff63ba97fcb01f55947e4513197c644c2c06cff1136a3ecc2fe87fb2162455c31b9113295d602e0f28777051609eac04c43d083e41eac03d693300b3b0488358039ebe527a9fecf1f27f96006a4d90acafff1c1c36f9624a6a7444c9a957fd8c825a6abfdc2b3239952b67f88443295944c6aa69130afeb17d4ad254118bf63edabf6c7730eea444caf891372ee94a0ea4d907aa6a7206446c9352aeeb20649a94f85a346538a7fbc5491fed3d16a348f8b2f0f357c1f98d60a263437ca669602a95b52b489857f79e0644c2ac8cd5f1ac251a4ac890fca2871894a5357f39d960f52ad2d6732b493ea61fc8f8a9e9f1d3c3ab8f8c9ea73d4c7a75227936a489c7a496f0adfb20649aa57998afa15bc91c53ed936a1fdc9f64f7d9e0e3c14897922914c252b2bd1cc472f463122795cfc71f0d583e2f78fb92c1e3e22913c9b5119217f49138f2b1d87444c7614fc7824a49cab24c39121713c6e78d8f250e6d4fae4df838927d53ac675889bca9935324adf818c9d633ac426b84df2c92) (ReplayFast.packedGroup 6 0x4e6c9f891ab1dde0a849d4809d0bfa5f247a691e326322d7c6b989bd0aee43746738d4b17a22d24b01976718ca406c677958f2d524ea46a291ff1aae34d4c5855fba7e2470c8d5843f19f617f4be490b11a063d348f18fbb2bf64c64b548d451aae35acb1e8fb52be247fc69a8d3f2f4940ce4db81d70aee26fcaf29033206a44fc2519375013a616c96057a59aa65e92af8c16502c23f5cc5d95d6b16335ac69f963d1aa63ed4bd2d0c12f495a6e21f969aafc726e44d9803908564eb484d569b936a17f47f887fb2d3647ee85886372755630e81c89b50ff626f47eb85a331864dd48e18ff1286210fc78f949f0bfa3d9c8aa89b323f600e49be53a598d24072aacc9b91d5e26f42d1954f0516556475789bd0b46553c4dc93a503be51ecbf198b113724e940f0954f2fe162c685b8eef316252642ff81ad25f955664da844304f6470c0ef95591fad62c60ef94411fae4e02bf1c9bd0b4640e485b80df29315fc6c2c93a8a74b3abc4de85a3051609eaaa7c505137140e64de85a33153110c95ccfd723855a6e41a88370bfa422c8ab914322253efea3d9088a21f3bb4150966eb187574c819979b136626f441a98c29d5f26e449e8eaf221e26f47df969b257226e44de969b2302443c7df98a9137e3abc49e90390e163aba81cc90f12264e9c47188e1201640e48c081310516553c4df87770fe61f547c191172c360a2c098971f127a4e94c4087d72fe2056cbf185f72a5a1e7439b86830cea19fc7bd92770d563dcc84657f182623c2cc1a554f936600e4215818726fa575a81cd795093662ac14590392a9d4ae6385890f136a4e9cbca849921e64604c5592b9274e5e5424d8499088662ac14598592fe262c474352b9936a110caeb826d0726026cb499560a07326dcc2c94412bae09b481c53a5937e1ddc9d2569b9f7e62a4757893d26ba1f34aa956e79b965b9c6e64fbf937a62a44df910f1d5e26e47df89b508865a6cc5489bf1d5e4d743bf877d22255a6e8c0969b1372460409898ab2ba6426c4d989bf0eee62b495c979511c654fc24c849b22263e448b78fbb2be20f4ab4dc835106e425495c93a71fa20a2c7c895d72a9d57c6c2c95d731613efe88789bd315226fc75789b91f7e4604af88835106e425495c828b274e3f447c895d72a9f26dc09898ab030e553c018912aabe304c4ae9909b136626fc3bb883727493efe75798a9137e4d743bf877d22254ae609889bf246a3d7488b8495090d4e969ae89bf310262b47e89117246962a688789b9127a62a49d295530e2226f495c89b9221e26f4b6e8eaf127a62a49d295530e223efc28e8a090a2215b4af8843b2d363e5446c891927ae24849d18443136a10ec4dc86652dba0e4428e851131520a2c0f185990f9a1f0c142819905464a944e48039007e3e94c2192ab297225dc4c58968a74726dc0ee96c727a65ecc1e1809d03324e24952854920d600c424a93a2abe326f44dc83910b32470a95cc9b3007210ac84d9361275b4df4a824fff87f23ffab4dc443136a199421d87150a3a14442b68fb9310226dc0ee96c727a65ecc7dd83c327125a6c2a4906b212a125495053a59f7e443c75789b92ba626f484d93a513655b762c584292db94e964de8391106e20d4ae9851d0a2262a449e828b03c616640ad93a52f425fec4da93ad050a422495c89b703320a8cc4095f1031a59bc7dc96cd02663e94c218921123a5ac44bb8969131652e4b854fbfa21e62a4757893d0e16554c7df89bd2ba6426c4d981e30e1615b449e859904da57047f8843f088626d441a85fd1fce423c3fb916b0e655706ae990bea2d745ac4db4fbf927a443cc548eaf0e16554cae989b91f7e26f484d89b32b8220dc41a81e33152597c1c895d30e1615b449e828b0b3242e42a391c3243642b4142969d0a923fc44da91ab30c6423c2fe818d1f761e8c39982072d855706887893d31523abc38595532ba63efc4de909b1366078c1c8856d136e1fc441a88372be21664ae093a521725e8448b897712d21f54490891d0fae423445f9183217e1fc422194ad2dc626d27dfc93d221e62a4757870b2aa6574c4de8fbf106a12841c8856d2d6e26d42fe909b136662a44dc859930ca40ea7dfd10f127a62a4757870b2aa626f44db8835072211ccae989b9127a16647df982f2386479c7f389b2b0cb470c77692fca13726e401c98289fcf26d4c40980c9f7f0e4421f89b90b32470a887c50513715b367dc9137122d54d62b68f87206654d2757c9b9127a0a2c75780392d9a623c887871102ca0584aa9890f274e04c4bca8185137a10acc148fd724ae51eca828e7b1f7d443eb6689b91d5e00e41458131030d3efea0e9110af1f39ecae756cd8a0a26e2a0cc09d249d62f65ff9204aaa7244c544890eb18b072c87754c1a8be56ca757c9b91d5e15dc0eb89bd298205940b08fd7318a1414aa989b913663abcc5e89bf29821c4428289bd02c205947eb98c502b6075c2bb935d260a235c90193812bae3e4404e92c32a523d24a0c96cd2d6d50660eb8577127a26d4b7891ab2a1a465410582050936124aaa9d7950262460424c849b0912575cbb0855b013a4b0c776843b2aa65064150823aad9b129cb6658c5a982058449e89b31d5e26f40b28fd70e2226e4c5e81d70aee4e9c25084a3092a245c87b98c502c205947eb85771366))))) (q (q (q (ReplayFast.packedGroup 6 0x425e84b900ca02b425c80a504da09a4c5ac89d04d1a895fbe8268d429f833f04bf75323a6465fba80ecc6b203948166009204b1fb63f44de5215884e4852c0cc99b30315bee18b96faad3b266cb4e57a587225e92c74d8e9137d61f6c3e89bca40348044db582b8b3260aac7bd8f7137963b6c7689bcb0b7616c4de58a583b26292c1ed83d1369605ec0b89b2a86f50dc4de5809b01226f2bbac8672ee959c677a9670ab5b56b44dc55bbab7626e2785c50b1e155eeebdd89beaf2f3bccbcb56eb88b65baa797c5a321595abe2ce96aea58b3bcc962542f855650bab2bcefb2cad50fe730943e9f9b11640af84f5295159560eb9654af9f574c19958ddb1ba26f2b6ec5092db95ffe3b297fea57f22fc95f54358de650d2a4ec45d29396356c6a97ceacf759ec7e64f159e2a3cba8d0c20b04754cee0b2933aa67b4cf48d05911aa8e4d146b3590f936a5594908590d8522635aa16c07925913f9e5ba8b731fce50b2a23c28b2bae4872c7ed8fd288d3f5602381011fa9642e2a7922eafb70c8cbed511580fa445279ac0371e69614e0469852a4832304920590982b65be2c83c15d02b23e1aaa5d54b23415f6e0ae97daafc35f844d9583bb076372ac82c36d307d640e3f887630fa964068ca8e85249163fe4de839130b55f86bf091dcaecf31447ad57d7afae26d2c6ad8d52ecd3f964dc8fe524b600c48249800b1fb02648fa58fb91e223bc80c588db11a4412c7cc9b50fee3b0ac7bc3891fb9406e45f89caa5cf4b9c80d51cd83de0ab48e656118a9e5844917573785165cdac7ac9b92406141484d58f383ae5ddac78c63f256d63be86f9016b1db0c5c89658eb82ca41227d8c39d0736575c7d8533da5c6437499e58e9ad7a5bdac73c59903de5ddac72c26f04ea4652c71c18d13ba062aa32c43f28c95a36b469204b1c3467cc4c56a99a365aa2c6fc9b300720a4492f5219a07a582a900c56d136a110c04f920103e607d490c9536b1bb0e442cc90bab1b726fc7e8965eb1b34e9c22d965eb1af575c90d57c585220584be2569b99de5a6ac6ad08f18a13ea62158350a1cf439c7d458d3937e3bb4b2e58d1af1e4abac67c9bd06fe63362119286b19759ac69a54dba9b626f2a33c29102b643b4a3358c9aa0a5262956c2f3255962ce4dc85050522426cbe29504b18f3ecc88990a0a3cf18f4c06582f9f7642c281dd50521115bc63fd96f0a56b26d43fd90b09db73b6c92b4ead9d5a4ad2c32c5f1245152b65ba810116e5610e86f984317ed624e5ba8b73312650b28c1c4911402122ab61c2b305095e7e0ac979eb0932dcc0819848acbf26fc4cd9644a2d7168c2cc923512f626fa847d1f31865610e5e89842af3b5e748d04fe79f3a5ab2c19d83313695706aeb827aae17110c94355938886564a7d2c09f057648c2b6fd6df136d4e8e67d8d02a583311c624952304a209348f4585b88864a12c48c9173122554a81ad0011b855e96332978d238542ee85d89bcb163343c4308d10ab1f21741b991a1265e5e76c37933cb1732d245e898b921be3e74bce55fba872544a886cd0f1a225b84886557bad5257a4abd56eb8b325baab4dcd03313151661569056a067510414255598262140c2ad8488ac5b012c7eb5881af9e4374628580fb01e26d2817d36f2d3e10ec74356f18dbe5bc2c41c44331054bf64df845b25393b5e6af8d611de30fbc1fb89c8af7b00e4bde529da53a26fab24c9bf0ada592295ad2b50a45443e1bf8fbd07b95ade0f1827a9d9b0434ae854bf865a52fab0ed0f72f29553e12d9252b087437cb0192b117e93bb6470908b22863f42855c499092e12f4ab053018a0a555a757c9b91d5e4c044cd89bf137a15b4af2839121721284251847308e242ac75793011dda26e2855c9b703ba42acc21854b2a9e144428e961d13923b3421d83232ec1553e4de856d136e0774251954f094226f42b683912d6e07740b289bd13720c8c88794991de23b5c2ff92fca21f26f414591c3050a443c844554fa6ea0274927820b296558764db82a7235d630e4de842b21113bb649e8eed02ca056cc614eed937a266c4df95e5072215b48e1843b1dda078cb0e854b30861f1c3e9828b14ee24f4142954f137a470c21f8443136a3fc449e832329325e6c84485ff035a26cc8179157310258b2aa7d8c30a220a8c4e458c3933626fc2b695e5137a0e4485c847314ee630ab16d1132c594c067578ce71372352c5e8901126465fbc980893d1bb23174aa795590e2205940b0815b17c640ccaac815b02c20594388954f1d5e26e449e89bd2fc651644de8fd70b4640e42b698c321725a6c8e15459aa9e55640b089bd2fc605947eb8eaf0b4626e481c815b0e2224f44df969b238540ce4db8c3321ba075c9838fd3261a40cc4cc8997137a35cc81c85a31fae5f8c4da8b5f29f251649028c2b2a4e31a480e96592bf626d40b089bd2fc605947eb89b703ae15dc0ad8711051626e449e845b0a8e4fc48e191ab0bfa5f2485887331f763ebc927820704164524a5991052bae5414b5155fb9c0257ec4dc909b26ca5412afdcb492c065d9c632901b19de4634684904d261e4c5cafd8ce718ba30cc5e8901126464c044db90dd260e3f4c98697ef1856549c634901d2cb22d7c5a496032ece319480d8cef1a124c3c8c6904d262e26d40eb857717c6352c49e8dd90946) (ReplayFast.packedGroup 6 0x43ccaac97951db23bbc0b2828b127a5fb490f9449087a108483d928506ba3ae429195d70a4a01e48cc80cb00725f3ab5bd6b714a23ac427084e509ae26fc4d99117297607943bb966ca98340a4a60503f826239cc9658ed3b0a63e1a8ebc91921421c3c7e854cb8532532abb8c4432ee15b76145944104f560e6c1c8eaeac3f26d45b098b8b0db3154a2d950b30d963c69ab965ca6a718dc80fc6b724fd610e4da8b5f3085425e84b901ea777025486c4fcb9f965b0a9fad0ab0919411e4da85fd1192411c9fa91572d415adeb66846109ea5f62c24d84916e93ea627c8fa8a11f3d6c84792e6a08f1fdc38293b52d42411a7d4c0391f51413ead493589feb359c7fa54f183c65b0ac4fc2ab2e6d3cdeb2d8d06a41735a47fa5429a76a50a27e3c1631f8d400eb578b5e9f3f3e7c4e558b9986226dc60e8be317a22d2480792ef317226cac8ccb7521ca2dcac5cd8b925d66462854c1e321515b36c1c96cca7ab26e419093d4a02b4054801558f99ce26e4c4c96a91a1e3444ac7933eb0db55d4c5e50a9870642a2ae6d5cd30a961963a5874d13953c6e4da8f1b30c94fae9f58a5330d948be529922eb2335e14a41950b32322dd45b9918f02023e74bd156cd937a26e4b66920b063a0c8c7e5520bb23626f490589b908564222b66d6cd1e6e266c4dc989f13795dd646c9774ad870a440ad96c2b0571e843994edb937213fc76d5457a00a4bba79bc9b9137a482c2158039127a3abcc8d8fb11e6e482c4de89b928ae07e40fb95053055515e4de920b32360a444dc842b007246a49f8970902ca515c9ba807925a203340655457a41626f4c8d82912e124fc48d591732d9a4a6c4a994569e6f3cdc0fc81f72a0a422279bc9b511920a448d493f125525c2438891ab22e64ff42fe97d51e9a4eac40f90451e7a3cdc79c8639304249fcb56925eafeb341cc48cd1d2fdd530621190aca417078c4d9920b298262444de89b92d9a3abcc8d97f51336627abfac9b70ade26d4464893d2fea0a2ca7885fd209e11c4b5b97092bae4fc49dd91ab21223eec31c91ff24ca4eacb398fad22c23c9cb44888d109d413e4db828b2fea15bc49e9709291a413c18e9380a09f26d44db828b29e217f49f8827b238646acaeb90b10e663eec7d7924f04164992b84c39b073a5702a60ceaf24165fb44d9529b87224a6ac36c38921513c7e2fa8f1f0e661b7cbb65881b10261b462890df1f3a5302905d8dd13713e8e6da8dc11ba6466c7d190152416400ac48c9b9137a0c5cc8d90bea9c720d4889884929c553c60ad94f0a26f00e42159260ad9b5b3489b89bd32361c2c4dc842b127a554cae99088ad3b574c8444fb1937210ac7d85137a26e5b344dc8039323626f4215975926fa05840b29505209544de89b8eaf32365a7489b96cd1d5e646c4de89b9007224f4c48893d2e12413ac48c9b52c924e9cc4893530f9a63c289bd6cd127a646c0f189bd2cda1c440b081652aa641248b94fb1862e60fc1aa8357083a3cb47d856cd93663abcc8d96cd226e5a76385897711ae56844dc89bd127a554c28289172ba620dc7fb89772d3a26244c2891d1242587c4db81dd13725b742b791d70a6e11c425184732b12470c121823d08923b4c0188f87055a40fa8ebc9b703ba26e4b6e856f05166294156921b02ca41248eb91c30a921124a2398f7136d511ea2396a324f2129cac491af30964412b0fc9b50cca1fdc46485fd2c3d63de04c9265041658527fbc8352df944deb6688d712ee26e44d9893d1d5e646c0f1828b137a44dc4db9777136a5fd4aa989171fee574c490891d0a6e11c4b5b815b2bae4fc4c7b91c322c246aca1790b10bfa51347a68fbb21f664ac9324ff79d5e646c49e96cd137a44dc0f189b71372554c28295d31fee3b64bf44ff79fee0abc9f8592b9f5a5a22bfac28b03c61c4413d4ff7936e62942b789b92dba0a2c0f193f1219e0a840b290491fee475a7f2c2a1235d44de46b8977131a25a43bc877b2226554c3889742ad9b116c4de991b2c9163ae3b196f2a53715b494d5523b1325aa4b70933f2a465e12bf6c9b50bfa1feca4b570988e2128c49e81e32ff61c2caa997092fda26dc156903f288d413e0f193eb2ff6413cbf689b6a09f0a2c0f191cd209e0584c7557ed8e16554c41b88352ba626e4bfe87f12fda444cb6691371f261b7cbab850b2d021b3c4768fe52fe95fee0ad97fa9fe736d46e08dd323363e8c84b901f2417482c7f9909d1b9d64a660e8c25202e6202c93cd591ad564960229110b2472fd40e78bf6ab7b116c2a795bcb243307497297852fa6552ac8fd553312220dc89b588dad8e0dd4c46575daeba094ca76591d9cc6024c88353538e264d4c7dc4ed19372107c9438ed1307d4a863c28780affb199cbfe57cb880a60fa8c9cc471892464cbe5589f88b6627c2a784972541646e2cc89bcb2332f44bc2954b1e7e6286c508bf4b14b0584c5254e38dbe5a027a7cbf51e9e2fda995d0011b8642746e8932b29c542fe4de843f217d645e2f88736b22b0a2c2cc827aa62f3e34822927eac1f19a4779960e9efb3df44da54a79df63bcca5352bb83ee395495d56f59cae393cb7a55ed9dee3bf4af653978fba4e5abacc1e32eb15b2e77e87792d9540264de859d29b9551622f81df2a894c2e98590089fa73f4c804530da6164c32806cfd32619)) (q (ReplayFast.packedGroup 6 0x574cc8d8f6330da26fc4348a8510de59d44de899b1372141484d89b3106e444c3ed8fd11f26631cb7f89b9136a5f6c221813123023e1cc41809b0932128417992af2c16124c7488e71041e4a9c7c558bbb1763e1a76fcedf308216644de5559a74e243a76fc93d1f4e26fc4cd984109c2646c437886d1f72554c48990f7121e4e9c43489bd2cea3ba4c3681310516123476f95593156126425d902f02b60632c8dd84130da646c28b8eaeafeb5964bfa50cb8bfe432ac22c25324a54ed63e387c3121d631e437967eb0a326d4159983cb1131f443e9890ea95f00e4215925eb08361b44de89b923020a2c9b980310262056cc30944130813abe7d389bf133626dc3bb8eaf2976540c9d391170a0a26e27d3c9b9137a3e9cc364f599a3a4132c61cb49136626d45af984d29f264827d3c1310516056c8c0986126020664a208282b2435e148f99920a5db4bb47d358c1b2424b8c8f99784a75b13d4c1cc28b307142e62ce89bcb07304c40c6586db0da60e42cc89bca37f3cfc899d50b314160e64dc983930da44cc4db893d0ada26f49ea98dd136a5bc48df90b908e64eb44de98c1136d4eb64d9803908564eb4c6153d59d624f544d9586d936e61b449e9839137e26f44dc8f59295e145418b899b0a0a09dc133988930a2631c4db87770fe221a4b3a89bd14624ed424f988327514ed628a827504ee266c43489bd087e28c4437886d276a59d449e984527ea21a44de843f10da59d44378a8511ae554cb7f94e131063e1c7c997ad2a32558478996672d01631ec6389b4a95f3d644dc9839137e61b44db8ee910de21b49da8869137a1ddcb3a87f1127a52bc13b826f04ce168c28298c7136a4e0422193a70942127c90191c131ea3a1c76886df2eae5a0439d81330bfe3b748a495e31f92148c0e791eb2bbe14949968112a703110c9da893d0a0a1ddc9c088e311ae3f4488990f30bf64cc44d98039226e10acabc98b3031239f4c689256a7034ed43f8920323824e047c986df2eae5a0409985ff2aae5adac63c86f10da4ed428287770fe217f4b7897c92d42546488991c1318e3dec3ea93cf2aa64cc47c1803f1e4624a47f59337125d4cc6a9f96630262061a7acc9b9307226fcc3689b710de21b49da8869137a1ddcb3a87f1127a52bc85d89b513365b8c2fe96f12f925a84282951922264704c638fb70faa554c9d38f7b1f0600fc7918f59125224ac4969331266a4f7c7f598bf27eb04c49fa4f338842503a827c079209d547e27a81312a3d61b6c1c986d1e66256c89989bd0b324a6c24f975ea53760e4c368f3303ca256c4de859925355d7e0f2975e9e6760e4c368f33136e26fc436877912aa253c4dc94af1f664702a57d0091d6226cac36c93d307261b4a579133136626e401c8291137a506c2cc8fb108564f549f891c31db6497c77780d11d5952bec3689b3052224f4c1c89b7137e21a4437967510da26f44dc93d5226e00e42158fad24be3ecca5785a331ea1414c8f93a71fa2426c92b90f31f1e103418e97c52f6e3e1c73e92aea95f26f421594b12176470c8b989b51fe21fec2fe94af1e723cec9a950bf885652c2c36d86d137a60e44dc89b73183166489998c106ba42fac60c93d31ba26d4b7885fd0ff616648e18ff11e6263048898f5f109946fe437886d12ae25447d991beb0bb516cc2e945f31795fc68d593f0b0db60e44df8869137a21b4b3a886f127a26dc7588fb330da26e4c6085a3274e26e4282849f094224f48e096f1136a620cbf8586d936e26fcc1c89bd30da26e42828869230221bc4368fb32cea24f414598ab02625e54c2c8499093642aca20828b2be240fa855c9b5317e1fecbe4914921556306c6089bcad6f60f47c3586db07226fc4de886d10de24f44db986d0b3a168c7d988d7122e23cc92891c0b0db60e44df89bd10da59d4437893d136e26e485d98bf2385630685d98c0abe3620caf85839b07214144dc585d98aa6174c365839936e60e4b5b845b137e26e424a89bd315a26dc4df930512ee266c2d194bb03ca5f8c2d189b91e3e26dabf1c9b32fc605848d458ad8262117cc2c98ad090e5f8c2b08ff729755b367eb95a8ad6f5adc4df96cd2fb15adeb5b96cd2fb14d86385899b29f61f6ca9f9902ad6f26f4b5b89b313725f8c01c816126c15ade4db98392c56445ca5d877705162f44808932325fe30746149309186230fc62e87790ef638044c689bd2d6e37646b991f117c62fac90f8b49201e4bbc9028c2528b630ec9d2988126166154b2d8ed9136e60e488b94bb131a26f446b93052f163c7c4dc4ed99b6243ccaac971f2f2a42740988d3509723b644dc8ce7260233bc8c68d092fde4c3c861931b25b6534cad3963d1ad6356469f91132fda110c7fb92391fa24c5c774948319f65cec1b09621006e00fc15291112a5a55f298bd80b262e42eaa41c9b9186226dc68198992b1e520ca89531782c23f5a7fbc5a32fda602c0b090389e3f5fb4c05816502c240e290fc9b73072445ca5d828b0ef6263449e89bd243e4c1491c90f31fa226e484d842b00725f14a82831724ae01e4bcb80cb2fda03c48ac521fa22e52ec3bb828b0ef60794b5b893d0b4653f48d493e527e246ac90f89b9213610ac01c9505062e01e478f80cb2fda3fdc07c80cd211647fc2fd97972ce65a047a68f270f261e0c3159316a43f) (q (ReplayFast.packedGroup 6 0x58dc7c559538bfe5262bb0c5772ec159264df846b0b2a5922ab7c9b9064255ba821d04332a300fc4dc578d8cca5e34943594f93720c9c9bd545585325152c71c12d036a638aca6d4ab1f0d652e4df95192c8965260af94a8b28f26dc7318e5b03ae453aa75c1d7051a53aa970c2fb32755adeb778a2d2d6d642ec8589beb0fb26f47eb987cb2535a249a7925a9d67437479f89b6a363153c8d889bea81317fc2fe9409246156b689095ac9f833f045fa932320222f4450a8bf69d6f3adc75958c78eee631a950c7652541423e8479928b1773f5cc5d57ddafba26cab3fc7772cfd3eae0ee8faaabe33ee4af85569aad226e2aa4d54925c16206aa49880ac2358444df56cd9c9e5b32b84ca472e11538e42394e2ac1f3bdcb0751f583b647d287dc76d21f562fe3ee98bea7c319949f054afa95e26ca7fecffd136944de89b89b2a7d74fac4df50a9a15226fa7d4c3211f5163ae3f998eab28b26fc91e8a872469431e86389be9e3f0a7c78f4e9fa3563a7ab70d6e1136950b60ed942cab7b56f44df57fd90d65ff295dce512575646ec8d968cb28726e4211937ab283020c936593f9cbe396caba593d9cca3984aba593b8aee0f52c9ccfaf034a1ce28bac6f922e939a604e8e6924c95dee4dd82e307c6499a8e2c56112f647144dd8a4d2ef564de01d9260b26b15dc8765933b0ee08eabbed0552ef93a6617e88212ae139a61d583d8a3eb02748fa4ebb9d7639a474c5931a69e121ac97c9b5013e5a4ac96d239136d46f609891bcafd326e401b97e8af83235cbe051bd8a0a46f27decfbd24cd4f7e9ef89beafd30dac9ce571992e25c62c7ad8f5137d64ae7dd9090a1f7266ca9954298db61b3ca144f859b9e38047c2584b936a424431c8f26a35f12cc50584aea4f31fe4a26518385ce460ab51c23f036a494ac7bc23f254d5a9e098855d2d4e5ea286fd0df17ea1d245fb5447903e213c42e92469d9720dc7db512f936a44bc7c68639244956b614595ad2bfd44f64da85f70cda44f29e8d11327a155a64dd82e32ad23b2c93357cf93760ba49b64ecda2225e52ae8d5d11d9a041c8884eb9937a167475c519988b2503c83a533788b2167419593369d730cacbef52939376109c03d9292afcf20dcbf35127937a111c9434eb385c23acc8935565a07a092cab25239a47226fa88fc1e50eee1db488f89b6ac4300e44dc573b80f656a298bd5111f0d5e3eb94978f24d55546aa889b6a473592c5459502a98353044de532b9c024caab69d3a72da5534e4cd951aa243075c1459120afbf5f7c4de537783ae05b40949376a31b62f490b968cada75b4c25450639f160b948314ed9936600d4079925eb1034b84c2a4e9b9ad2551ac20c23f30815f868ed97e09cf739ec74d588d847e0904c46837106f23e2a90fc143057608eabecc5ff10994eee4da80f127753fde04d9264aac306d40dc936f05e65582752d7291d4950fea1f8249049e2722baec1252eba088278fc43923215f8e7468e8107b158de7488e8307b1419e7c390672a5e58da936c9bb24da49bac56cc252a4e3104a2d503f9fae55c2979cf8b220a4bcaaf8d11330693a1e21f82fb1d0d42ae89b8e89295d48ce4da8095255e3a449195561aac243aac6ad6ff31054b8680792fb17d662f461392e131aa64a29a9c2f92ae141864db87f320c13e7e4598ef111763e7a756c4431fae477a777cfd73105423e972908eb06f26d40789836aa9730ccaa54edb80f2561a7d8c04b1f0d5d7e4da8b6129865532a6ac43129a94a6e03e92649d3f3eec34d92309d533aa474f924ab17f0a740988186aadf26e4211956ea7bf1ddc91d5791a78255b4bc85595a0aa56527adc1e129fd56761d083a92b3a0f647f8884cafa75114b8351918a064642774c58f0b2627228e4d1c91dd14b9e14681d729dd4cae6df932ab253403c97d8beb317a4bbc86f9929183a4b9497397d31eb54cd627c94d0a66f13d4a684febacca3f9a7c1d6bf1f154f3e7eb9286ad6f04bc25e848aa66326fc4bb9330b1a34444bca58b3936e050c8d955f9a1f257e29f0c7f727c1561e0989586a6634d5c91a532d8fe61ddcb3e575781364652c7ad09524694e0674883d4accf26cc14c91369e27430c98c575d86ca0dacbae53f585e20d941b1540b8546502abaed8ab2eb957e688295f91f155b869128a6d244563c64df897731e159f63ee967ca6230aec4db564b937e1ddcb2555a38286568a73ecf8f1fa13af60b8859d09dd3b267648ebd095559364df876d2c9958beb1789bea9db091ca764ee59f164084768c04906c5521e6df909d290d3ba694789cab157097412c8f8ab08304dc11d502f83d24b42afcc07f2bf1572e61295cb30a9646e809921731793ff63f98ffcad8b26d407896c4a1f308fc09790f8ab43235cad055e5abca266c4df4edf936a03c4b274fa7936a0aec04f8443210d61b64de89b730da3e9c76f991b205e61044df899b10de62ac4dc8505026221a4b3a8a850eee574c774883722263f447c996ff2302056c133983904ea163cc2c8ed12fd65a7c7c3940f0aae124c96c821b09423b9473e83d6a62b33ec98a93111a1e3444b708d0710ba5964ad98eaf98a240728c9d785083e464a817c59930815896ae99005201e2d7c5a48443226a4a1ac55d841315616644de52a193061b549509624b1573e9c4db87631dbe) (ReplayFast.packedGroup 6 0x26f4cf689b9085639fc3ee99e91c9e3954c3e59f7b23640145af900f169241ec0708f2d28815dbe21583172edd67d647091c09cff09fc06980e3238646a401c8e7f019567b6cf689b8b3e7110c1c7907eb3e326ec8ae9277269e445acf7c15b20d160764c3981cb3db646c8078b49137a10ac18e99ed137a646c802844316bd67b61c79286b3d7235c8bf54a58b3a5292cf4c9b908565f1401c85052a0a496c16f95d72f795b5607896d4b3cf059c86759e597c6485ccc559e3b15a4e92cf0d52728b630fcc188c30b3bf16744de4f5186860d042444f559eaa3d4439c59258d66231491257d9936e075c1229248ab830a2cae05707aa5e5c1a7a3d02b1e8e522ace7c9b5339e5f649185579936a12ec25e903d08863f24abc9924b3bb143428989c8b2834154ca08f8aa26344c497559db936e025c742924cb3b34e9c2bc8533218d675e1d383a504354c4eae990f709b64502a3ccb61136a26cca619478a35f0bc425d91aeaa9f06d4095954ea61f4c3c98997a71a0d559eab389b4b3ab08ac1169230b3a7403c97753b98bfa1fec9dc93aab3a3190c46486aab39f01442239230ab2b399472f959513755b7eb6f9854a3bf26f49ac91deb3172facc5e584fb09e26dacb3c7910f2a1ccaa14cef51df23bf43be9428a1f3157487c556388be558a9e2c7f12789435e86b968732cd5eee2bc96750a6a5eea92fd25f23da662abe3d371030a072cbe453d3a7a65f1ace6d6251379523622d948cb397059cc0596af136d672615082af13915dc6bb889bcb38b16747ef4f33885e3ccaad1d5a3235e12b47d799c4ae0326d42219700b38f497cabb9790b38b24f4b1d59c38e6e1e5c39c59c1aea64412cdfc9bf13364f7aa67c319299d6386c708d3ea4eb1d1493a59bd987e3152cddc8f911fa272a749d4ad30bd3a167428e9307b166e64769250b36f24e4b1d577d86fe5df2bfbceff2fed66d62bc9146afef3c04bfb59b38eee48f2cd8c9b70ae2607a88cd1192a6d5406a8096feb35f0dfc1c88395137626fc4cd9304b35b4ccc32459ab806e06e40c44ea79d463a9c0c655f5abea26dacd4c99b137d56864cd95a0af874e9c26c97c2b34f3994730812b26de6182cd2c1b930c1668e87b8923271d49161b29244b3431b6439553efa7de26d2ccfc2e3307d65decbb89beb33b04c4a9856d1825e5b42b55c5792d55666e2b098d2af7b04c4bde59998a0a3a549bc9055006e4f02ccbcfd1121d533e27994ceaac7048cab156cfa1ee13cc48b53e990ea4fa2c00d0af1fa15f762b0854d32894da64dc843500724da2821d0432fb95ea6bd4855d0262020ca989182a2470ba48e74f7189e63ac4277570f85b65c3aae2c0372b893c862b0945caa7b04a4a9e528186e626e2ad7cf8b26de00ccad75405a80a4942a91cd033132548c688524585c64912950c5772a6d3c7e2c68f1ea4e349c44dd4ffd936a23247fe50538ada414a868c5971cd53cee4da85fd1e75605e14593709e1b0274c595629827e41bacc8c86d332221bc46b9629235a248c49c8914b32b0aacc59562990da21bccc891ad1246235cb14894f22fd58a6ae989bd2cea58a42d19995137a58a42d195d310da21bc8d696750db225e44d987e50c5a40dc4dc90bb136a3c344de96290b4659d44d9862d0fca26e485d89b50db251c44cc89971246235c4bc87af0f5a1ec4c0b86d9136651c43d687af137a58a42d196750c5a1f944dc90bb136a574c436886f235a248c46b89791e5e41fc78b8a6b29aa43442118ff125424a043c48f211f1a206c47a8f7122b5605ec0b8f8d103623d447b94212972448a786c9b703ae3c34b3a95d330013c3683e8f0d20fe5ac47d7938d235642c42bb96ceb32b5e6c4dc5123917e448ab14c86d10de66448d6892311ae45fa868c9bd29aa21b443791ad11ae1b6486896b11e2e3c344dc842b27cd4d5ecc888d71336474acc9d4412cd9664636c89b9201226cc3f2862d12f242e4cc889b5332640dc436967510de50149ab900913663bd47c79170a6af54649ab96b12c523ebc4db857703ae493ccb28fbb2162470acc9d009136621b443796bd0ede3e3c8b85991a17259d485d89b8b31f18ec45588a2b31b26d42fe88c90ff6190c91154df83c6537abb5cfad010a5dac91555f38eee57cacc5d577241a4e72946c29525195a2e0b2968ab313049c22f848cb2ef235ccbb598793061ec445a88fb251d66164de8443319d660e17983e307ad54564dd84272a2960ce1569832b30346ac3f8827ca18b0cbc1c7907eb2f365e44df597db2fa26f42ce90c4b2fb65f44de597f870648d2cbec32113714cc64df886d26615f9619897e4b2f726d404d9692b2f34d5ccbbc979328965d603b808d24c9460e87a9182b2e715842a6964ab2e324c449a9420b2df3f444df596d808a3f2275ec3211d793d2e4de83212f3540ce1459032a18b26f486290890886109c7a5596b9caa5b32cb4c1b5025a0642cb3d27b20323eb49305965a3561fec92459639f76190c92751a9abae46a2cb0c5ef1f6d657ec9e9512a92f09e4b839496b0ff61fc8ca595983ca6562a4bd1ab292e26daa91d8992a462174687595d851a5104141595b86c20d7c91859598a7248eacabd2e7142654ea8c2c9bf11ae461289fc98d30ad5dd641a9774a45f26fc917913eb0af21a446b9856a3073e2c8889182b2ab)))) (q (q (ReplayFast.packedGroup 6 0x3c660eb995716be401497d99e51e3226f2d0fd005201e2d849f08b4ab43b3ca48025a1ba5f64d9ccf24f29b1ba2d7a825d04b20923ca2d0cc99b0fb21d8c9e287012a7e199cb8491c0a00726f4b2a99e525f6400c802576faede26f286fc9b718664374cde591b936a2d7ca9990051696646c9778c2721be610ad0bc1432d2147ce4db8c3123e666f28edc2e523b5685661989b725fe43749835a13a5fe30ac9845a0b8cda19acd055a118a0a65a2d07d0852a05516e6158c3f28b5530e4da8b6129863f0ad06cc5d201a552c15692b2a67f3f4499f5a0b8dea16644df98db1fa25c24a8c554b986226dc97f9307261247cc60e8c289d9323cc6d85885b10a071c0e48ed69d7f3afc7649256a04b0c8c81250838516420a752d6eb1379648609f92caa5cb4b94c905025884e0c7401c9024a22b0e2c88a51d5937259d443491d51d496486c90954aab7726e417495baa17f42fc4de51e9abde52b48f4918eb413638c81e4e9faba666144dc4fb19f623a7ad03c9bd0886471abd2d7a51379676eced8f8ab40b26dc4da809f055a613c8435a03a2b2495abbdc9bb06fe5dead00c077011e0e2c0f69264a34f15d48d351fd9cc6396c146910500fe075c8fe56c5936a0ab4b6252898fc64a528add15b29aa4a22863c9bf10d2263486350538722414acffc34306825e52abdd57b313167f60f281d7297626dacfdc32113713b4e7eb8ed2b3f326d404a96372c153a464da809f0896580474892e09fbb395472790291fb94cfe7c486d128095aa6c4c96a92f4e4cfabe7c9bb086a5f3a729c2df091150ee4dd88692969532e4df8875247144e61459138ac233e1c0189066a85b26cc03c9666a2871dec8a151cd853226fc0f291cd0b3205940b09049285a5842871c9bb00fa438a8d6c3fd07f65a7ab66c3210b2a13bab12cff1250d65862ef9960b2d704ec25e84acae475114b918f86acfb1df43fb967caa3f1674b365771931a422c91d59cdabc626e2a9ad6db14de585aa53d0150b42425aaefcb7516e657bcaef9746a05f26d42219210ae131b7c82f505baba64a1ac73c7b5048a26dac85cd5f11663582b95c50513760ba4b958423328640a47525383937e21a4b265495afb63e1abb5c42313795d661728f8aa79f0754a844f29a85a5412ba1c15b294567b6cf68bd10fba1f9439387170e3a0a74ba189bf1e5217f4ba189bf33da2f4438e8bf7317a1f74393871729f20a740ad92d71692403c97d8fc316be0acc9e787fb137a5294a5182830b465d640f2917f1372198431e916f274e235c8de89ba9e53679497d9005201e2d7c5a486890ce23ca43fd97c89e5326dccab92e72a76075c0bf817b02fa24e4be496711372428434d95d3226a623c92189bd269e168c2c9858f22fe62349d388d711c63f4411191bd1e525daa9e7cbd10fba056cc4f89b6a5af2f443ee87270e2e1c7414e867b0ce2056c2fe89bd313e26dc3fd92d7137a67bc22181e103be26e421595052fb64f3a96bd56b24523fc431e97590b3a4b5ca4a8f5b03be06bc9ac91df27063f5abacc93921421cfc36f9112b0272384c095743b3da2f443ee974333da2f443ee87170e3a0a742fe8939137a078c2cc94df04fe46ac39b57439692403c97d99e502b65d0c4de59ed853a646c8078b490cf619c44de99ed2eb24ed6c8d89bd201e2d24cf689bf0b325944b248939137e078c8b993b5274e642abacc9bf200a2d7c8078b492eb2639c2cc81e302c205944db905b2e12036c071902f294e54d2c09cfd111c6604aa53c5fd0ff66742cf6d9ed323626f4a5387dd200a2d7cb3a900f16926734bb880bf2a3d67368078b490d0a59d4ce6900516be110ccb587db201e2d2434282752c4a21bca2a89baac4b59d4ce68fd12c4a53eacb5d07f238e574c4dd886f1fa253eaa53d91b200a2d7c4de844333da59d48078b490d0a529ccf69675323640145af89bd202265acb6689bb0e4e5894437886d088659d48d685a3238626e28d6d1ad12223f444718f8f22e1529ea53887310ea225c43499cd137641c4ae997d50652532aa53d91b137a67b4b3a900f16921a14a53943b084e394cbe789b8b3d3510496856cda022646c8028b5f137a6794221900f169241c48c589b933ef5514a82543bb236403c5a4868533da59d44de94a71376394e437886d2cea67347c48f931fa23ecc8028b5f201e2d24a658e571ca650ec8028b5f0886027c950543b936e1fec36f9625336e57542d1943aa997532c3fd8fb31f123f4436f99f7336d532e4db953b1cff4d94aeb59cdb39a54b2cfbd43b0566056ccfb995cb32f54b4ccb54a7b23640145af84430b3a059c83f8331065e5a12cf6d91b137a67b48078b490b3a53744dc59edb3da646c8028b5f201e2d244de9011053a529c73f94cb33ca41a4a97816d00f25b32cb5c7dd294a6792babc579131a5d5aa65c9bd294e646c8078b49200a2d7c14e94cb32d667a2a65c07933d139fe73f991b201e2d2414e87dd137209dcbde55879f0e3e4403c8fd11eba561aa53ce7f04e226f42d199ed3236403c5a48681200a2d7c80881d7288226dc7c794a71fa2532ccf299f92ba624e4b4b59f98096496401789b8a99700b449c99f72de2444c48c90f7299567de01685a3297a4c4ca654e7f9cfe646c8078b4933da26f44dc842b28f667da73fc29d323640145af900f1692) (ReplayFast.packedGroup 6 0x14439951cda41e522a73eceb72a4d4356618986ead8f2724b6390d4aff7123c516848ab0bb26dc61990dd18763aba802d005317a4814b5a9456a9e3687c5f5920533ca2f44a2b59e3a606678ad09d0171d6e4c248f99a12b41b405c75b93092a4e684a825d49913713f0ed0f8fc2afdf347cbf759139a3e644a826cd1f20994c3e68e9912acb7596c9875843acb63422b2cd659261d4076629901cb0ab314cc2a4fc19f8230a2847cfc118554bfe7e092fea6474c8c6144eb7a64630aa80bd32325fd580eb019016a5d7580c9755013ac06309a807d00f20254bee80792faa00b401480959e19e0a678299fd6bd267d6506ca089baab5f056cad74eb59d6a3adac63c86d318d5caeb9589b8acfb1becb3e5771aee226fab91d5d72e45654e1919952aa9355248475129a25226f2b84c6f32e116496c9289b4b3fb078ccfe5615936e027cb0a59f3b3e626f27eecfdd13796076c0e89beb3971674ce5553d83b254f2c5ad8b513714cc677d9330b06760cc4da560f888642c2862d0c513795cee1c2973a9f57116c7d54ef59dea583abe0d7c1137d64860ac9920a1b7436c4da571bae3626faad4c3932b51450e4379142a853237ca145959a74e65627e5cfcb13794bbe35a80caa5af4d3c7b84fcbabb61664b618fcb0736506acf0d48b0dae1caac8dd51922d55a364cd900b2be558ee2d189bcaf83266cbe04fa588863e92b5dcce72539552ea7491b926dd678e98499e2b3cf0a44cf353b5a0165b5ad09d3a51fa5678ecf18fd2b42b4e9c46b91b8a2530c84894529da53a2f448089323342a4a745e890112646684c806930d18ba4ed494e9a13201a4c34aa58c5d2d7626f4215899b0ec62f4480893230e1658ecb468c2b23ca47ccc848be3323667840b281611fae616ab5dd29d34264034986954b18ba26fcb5d968d200a63745af56bb937a2f44808932318565aec8f992d7279a2f8c977984333c205940b0904ab08726f43858939136a610cc398b4b0f3e4ad41c891c2a76b307461498ad2d1a40148078b6116be2d2c9da8665341a53c42cc89bca9e32f4480894f117c62facc2e8c3f186260c40b281612ff568364df877729a568564db9a15201a4c34d06952718ba2f44808932318565a34802900f16c22d7c5a587f721f639f48e689bc9cfb54ccaf28e7cb41b307461490deaa97317414882772f79684e94e8bd120224c8c97f9a132a964c24b468c29200a30745af92d7341a05940b09a20a5af40145b087fb201e2d2c5af87631cfa5794a994e7db0621c340b281612de6266c4df97fba09626f294ec9bd253a4c8c97d900516be3f045f1815b2ff6168ca5196c328f639f2bfdcfc126464bec8078b4b17c640448028b6116be5fec4df92d705660a44b4a8fc117c64c8c97d900516be576c215803928f6510428282df24b55a56b4a99ef0dea1994b3e93e1258a60643bf99f4a53b4bfc94e8c1d34360a3460e8f19201a4c3462e87d928b64024ade545b9862516c8048701343a59844df899b2c764bec8c699033432056ca7489bd1696599c880819b298607f44dd9a0b0509686e4db9a15201a4c3462e90df1856686c4cd9479200a2d848078b4b0eda4f82d0dda1b13794a766149309201a4c3462e98ad137a4a7462e937726ce4bec7949004a6cf4d9ccf25377933626fa94ed0df253a26fc9bb93970eee1f7421589b516c2401497d99e50dea4f1401c829102b619a43338fd10a0a480cb6a94e932d2481a9abcf911fa14b1641b92c4a53b4ddc94e935721be4e5c5b0900525f65feccf2529d8b32116c94e5357936a2d7c332900525f66794b1f93cd136d39f621595e52111576e017816f2e0b0c8cb8253779696403c97d99e5085600e4148957726fa056c148803908561414aa294e932d254149035a1fa00a4bead0dc9bf03ae0a342cc9a1b200a2d7c90e816502c2412a801c9bb20525f3aa3cc9b725f60a34cf29479136a056ca74819f200551e60ad80390dea1db49f093c70cda19ac4de8fd108561414901996924bd59868049a1d02b626f42cc9661033653a2b1dd005201e2d84c758b4aa6cf57940ad9661033653a2d0ed9e525f640148078b4b34323ca44df56bb98565aeaadecf19201a3174ade8f19201a31749869a1d0e0230743ec899b26ce58ec49c9903343230ac8f28c2728f25bc4805866b23816876c6e89beab7b26d44de95bd183a26f438087630fb2266caf9900b0cda5bac938914732961e8482c56bb984e47929b3d367055a075c60e828d2d764e5cd0e899b183a1d8cb159a1f13765f3c9d3953f2cea4ddc4de95db1cfa40a2d0ec09f200626f402593650886551495056bbad76027c93885770286610411d820f041208348db80f3207a68744cd93572609687688882e50a0a121a8e9c99b11ae474a9b3d6eb1379400ec1984431379687e60e898d2c565ae4be74f19983a684caa58f1903ae687c4de900313361d8c3ec93c534322d2c8078b4b242e62f40eb92fb33ca4d9c88094c3341626ead0fc9bf0ec6687caf29a1d3435687e4de8599343e686a78ccf193446683437c9a2525ce16644de5a25937e58ec0b7816d3441688e0eb828d16be401497d99e50556056c14152c58bf24b12d10c9bd26ca110c7eb842b2a0a4a1ab1dc76933ca24e497d9005201e2d845a587fb2c765f243c687210e3651c48508e9f1375)) (q (ReplayFast.packedGroup 6 0x1c04bdc968d0cda5bfcd3889b908564604cfb827704ca09cca97969d238669bca0e893d006a4444c8d90591f5e68dc96859f793660a344db9271137a69cc4cd87010fb25a348bf89b3137210ac87b8039226e4c5c03c99f724bd68de1e584aab237266c4bd876d2dfe646cca5969d08b668dc49e9252b4df26cc215899b0eda25ec3ec87012d1a691cbdc866d20ca69bc36890590f161e02d37d6eb329569c61c883952cb969ce4d98291137200e49b95837936a110cc1b897b0eda5174c6c9a7321da0114d385271937226d44d989bd2bb649c413b816d30f949c64d99271136a26f44d98443306e69bc159957932da1db44cd897b33113c464dd82e906fe460421593bf25264ea47c381232ff563566788d032af56626aed93170a0a3e2c17982e52f2a66249d393a91fae6352d37d1d334dd69c60d49253a90a3e2a770c54f2ddd4c5e1488039342148b67ce922cae7b0dfc221973cb16726ec174837f3332499a963c97b0eda266c137859904ea636cc6992c731655df6179977cad3b5a74b4b57b384ea0aac2bb81430fb21db44cd897b348e652c7c986d120b21e84c7297b3013a4c5c81b54c79366460401c9027320d5e962fe97a4b01f0bcc25d84aa9dcf54648a386d120b23c863c59470af4b5e94b3a89b5137a110c2ff98511372509e85d949504ea6482a4ad18129295e962ff97a5284e26f4d2a9a19136d509ebd28701136a17fc3b6899b1366509c4de84432846026c1598fc923a655e479089b50bfe26cc159876d0886508c04d91d32af23f244bd945d31b243b4875903d079204e4a4293f90a3a26e421592872a0a048cbfd8ee7301e531c770819324a5531e4d985ff136a0acc7e4903d04ea558a790c9bb06fe109c790903d250e26e4ae9950508be048ca42907521ee531abd2c9b50eda266cbd29a710e5e1f6c78889bd0e161f542cc866731b626ec74f96b4b4e3056c3b689b5136669c44dd89bd06fe3c8422185ff13361c2c83895d331c640f4d3358e3b1c643dcbe194c729093c864dd82e7298a3c84aca5a71936626d42ff876d12f66364a2e89bd088669cc9dd9a7128cd5e963b694270e5e26f43ed899b2f4a26ec1bf870b0faa54fcbd0873131115e963b694270e5e26d44cd87db0e161f54bd289b8b1cf3124c738c46b4f33994731974aa21b3bfc780910cb4ef3c1c784910cb4eb396c72e974aa84f26cc4de89b50bfe110ca1182b32af2509c3b6897b31b2517487583c9238626e2a13da07137569ce3b6897b31b251748769a73320e509cabc81a70342512ad39c9b50886026cc1e9219034e5212d38da4931c569bea8b89b2b2f3339cd2d55478bfa3a94aa389b4a99726fc3b694cb32f169964df876d34c9551ebe092d313715b66b6c9574acf759ecaa359eb933667aacc3d9872a494c5e7d69316b4db20f441f9552b4d726e401c843505d24da451a97aaad9b145c23596cc9e233c4478787d4ab3f266c46b959ead9b057cb665a0bb41642b2824d0491f553a5e74b92bab4d367e47c55a67936a0acc7e44fa59f4a26d2c77d8ef348169964cd9976b4c71db44df5a439866690c4db5a6193720c5c1b59a1ca2fb50348be8f8cb4bf6264c895a5d87165c8abfac83d2fe94e1618e9384ab9f5a3cae7983eb4b733bcd2857ef936e339cbb197ef348233bad21d87934856966c3c98eead53467cb545a178aee685ad2bd3a91f0e472c0949272b4ab26d4221809f27b5694e2b6845b25315e9633486672f4a4b4cc6d5a51b0865fbad27c32108464daabfac8491a2233ecbfa5041a08213ba884c57922124542c8ec9b71cb66472d26d3a70e2213a44875a4ba74e136487b917eb49314144dc595fa5d65e1467389b9305a657c8cb537797c653c4aa69376b48f3a948a35a4597c62d7c4d98b4929f25534958579d936e30cc86e979cb48730ecd20d0dd2e915b264da89b701265b22d1fc2e906a168f68f88d4b1aa568ee1c689bca49b46ac3f8924cb47306a48375a3788b643b29e7cbf517ee648c9e79574ac0347cc60e98acb44317fcd1056c9ad925802d1ad56321da3e2a90cc9b5088648629b6d36d1375442ea6a8423221568ceaba9878a817502c85b5a31a032483c7c65745870a5d12922d245137168be975986f2bde62829c8d391137d68b60f09852b4570a0c509827ea7eb147c028844727e968a627a9530a56361e45fb8bf5136a2d7c9589376ad9b13e4b66567b9a9659ea91cc9bf210a48e2ba5d74b1371689e7ac97a720994b9e25e92e6b3cb403ccf28bd0b43b10acd0e52e7827612aacfad9f5137968964dc89b3053200e4282925ea9e32f8ca7857efb1225fbcbd3d7a71a056676145999c9fc326d40268fe0b4476264bb39476a3b726e41b291daa53702741c2929aa78b26e41b282e523b93ca68d587f704f14d9e99b89bca6ef61e4a669012ad6b3f44a7d59c184824444ce0596d936a03cccb6520589ea62faa7bc9b7013e4f7450c94f6a2f760ec07e917aa01f403cc5e92052d6a674aa3cc215042e4982878d0f120c5682e9b29504a98726d493080cb0cca1ad486d518daa1a4f4ab30d021343b00d49ce55bdb1de5d24c2a945ba1ba43529b6c42726d93c66d0f92fb16be2d2414c99eeb43726d45af94f92a9967d621f8317319d60660ad989ea77f26ec1bf93bea55b4dbc9569695a6de0fac1f8969eb443) (q (ReplayFast.packedGroup 6 0x62f44db962b137626fc4de93cd20c226e4bdc97c5052240949b457b9ac5626ec4dc82e9084e26fc4c6899b0eda1f6438097b92d1a19b4b5c95032fba1414d0792931f2654148ea95bb2751616e4dc89bd136a6954c5e89b72c5626ec21389bf13364f341bf946d30b6110cb8591811d3e0c8c159827704ea55e4cb6973b1e224ea47c399732c5268d444b8895127a0f44ce759fb88b23af628b8ebca0075514801538989724e22bb2c9392ec962f6b7589bc9f873f0cc5e53cdb4aa69944de93cd34aa69944de8599136e26e4cfd9a5534ca63fc3328fcb1f9963fed2a89b9137a10acd3298ff136967eed2a9a65137a4f344dc89b734aa0a444de9a65085600e489b947903fa1664d2a99fb2b3e69944de8391245d4a16861931ab47f1414d1f59fb937a6954d32859933f66954d3293cd137967ee4dc89bd34aa67ecd3289bb0712109c4db8763250a505c7f883232532506c4de9a5534ca26ec213838908864a12a0dc9b50fe6190ca0d95a1131a5134830887510e64a5caa38fb90f621eacb7099eb31be1aeca92541b937226f4d2a9a6513760e24a0b8427250a15b41e7941b1d2e4af4a825299937226ec1c49a550ac225e42b683c5253249b403e9374adc326d432196e0b3f726f4b2a89bd34aa67ec2ca9a64b40f26fc4c69382b3f726f4cfd9a07136e69543b1913f2c91681ecfd89b734aa681c4da94cb137a5b344dc54cba99617e43368ffcb40f681c4dd4fcdb4aa551c7fe59fb937a167ccfd8fcca68363049a0506191921994857876d0fb626dc830898d0c861fccb3f93f733a221cc4708821106a3e344518f6d25215e7e0f5845f2f3d51363fa944cb19b0c5cc6659d18be61abcce8599f9372108cccf5a55b4aa1164a7b56d9a5d65d9ab72c9bd065e67caa7bc9bd34aa145c75e89b8ab6b1bfcada4ebd89e63af2a8ac0852a2944ee09f913aaebf2d2cbaf5311a62253daa76d4ed204151d6a3a96e52db1642e17d9760a69b352c9a697a71aad644e6a5931d2632355c8668d3534b55e9e98797a7322545368a6990b30c9651e5ba86c116e563ae1c889bca98f1c2c49c9552a14b1c2c852548d88565c2a8f1cb7516e652b4360986ab0cb61948f15829863a60a2770c54f1dc2418a971d5df25c55a762219284b4ab69544df89bd0b324bf2c5dccfb32bd60a601c850505be60a2cc1c391072a4d7279acf3513714846b128f30ae175c2c4de5271aba64da2d2ac9b934aa49c4908998321f626cc21a89bd06fe62eca36969d291962ee17493390a0a266cc5d876d311e4f1c80593a0b1774604a978577005e00d49d498bb288a68d2a25c16f2a5e4ea4a255983b4aa4844938899b137a1c2ccc194c731d60aacca35983a4e243eccc154c7884626cc01c82912aed660ecc189b3052226cc01c94c72781660e9b78a0d0aee050cc07837f0aee4dbc0ce99353306117c04e98c92751695690889bd24e226d42bb899b34aa0114b9e81b1290a4e9c74f93a0a42349c42bb81430eda26ec90892192f4a4e5c15592c5258e546436897d928e1486690889bb24e248649a9969d13714d4e4da89b3243226f4938809f2cea110c9a98fa5009615dc7d3823f288a487a963d2c50eda4e5c4de92c7258a4adcb288faaa56f636c95b8fbb34e55e96bd289b5240221bcca589b924e20aec38097a5133645fca1394f6a40326e44da89bd24e2695402597a523024804b269398a40326f4380927102865e944cd917f2c8a509c900594b8e0254fcca55399a88a4f72b4ec99b0e021f643b689bd10de4604b4e900b2d1a3f449cc9a731f1e0274a22952f34ad5a764de8ea5127226cc215918113365a5cb4e883704ce5eca90cd211137649c490c948d137148664d989b524e2027c4dd98d9326a26e44de9181243249c47d289b5013e0aec0258577288a6102a46c99b13661db4a4689bd2302266c38087d90eda402cb46939934e63eec04e935b2a5e3f447c7944534ad52364de842b31b215dc0a1964522d60e44a46969d127a12c423e92bb341569ce1558577028661fa908d21121f669ca908d2712f4a26d415d89bd242253dc4da8443013e0aec4dd897b0aee266cc0b9a711d8263dcc979a68a42326d44de844324e2027c15d89bb0aee050c4cd89b31f4a4844abc804b306e59d4436886f26a6421c7dc81b5025a4dc4a228443013e648496492a0a6e302f405d9371031e692cd1c5837936a0aecabc809f088648442bb814331b260dcc9a93f920de682490c851d0a064a9c125990eac53117cb14597f8e16640ad1dda3b32fd49c64db927134324d8ab26c7012a7e652c4cd876d273226f4b75916f10de1e64b26594b91c63f4488995b4a84f1c043b6899b137a509ca3886d10e465bacca586691d95509e4cd876d348e4e5c4da87010fb61e1c3c587d520b26374334994aa6c749c487d936324e25e94c0bc9b5137204c44de953f11c2238c28297db302e55147eb5817b02e3e44a1358179fa23ee48899663302d4d8e4dc828b137a4d8c4dd976b02b662ca9b1d2710fb626dc3b6899b12f64d8c3f996f3318e1c54c6996eb13794d8e4dc89bd136a110c4db899b0eda25ecd3896ff33f2056cbed899b0eda25ecb7f81310a0a4d8c74a826721753a562218e95031a3e2cab082f331064ea2938d271137244044dd5271a4e226cc4db876d133625ec4de9a730fb2) (ReplayFast.packedGroup 6 0x26cc4dd89b720ab26f4ae092cf23fe3eec95a50858e221c1cb9b91ab1d85496e92d8fcf2109580e4de84231fba42b41c395c0b1df46fc83c98ef299a580a98bc28b137626f421193171272235c773963b22e2462c1bf998528f60c7498995052bae0494753d6692a62061c75390550672499a842c1792efd66e62cc963b11ae2634cdc87070e1e4214bc5923b2ee21dec41a935511d65822cdcc8d71272554c8bf8837106a5dc48459085337265128b8c9230df2245a773c9bd1dce51ec18e93f12b8247fc1c580d923853b9e4de842320f63f7485683872b825104aeb81df3192037485b5317937a108c190859d02ce44a4a7a90b7070e0374a4c96dca3cf26d449c91e725695cee6739196af9b5f344da53299b7e4ca27d1cdbf1f4555864de837f2d3965b68c792eaab6b17ecada589f8dea1df43bf8a7d0f9e4704b388fd0a8a324e43bd877932ce51448e04ffb85163fea83cda41237d3be64dc89bb0aba4e1a859c6f912721fc4b1f86672a7e47048598ef90dbe41e28eac443259d438e4dd838b21c5549e6b9985aa6434c6c99056d7ab7a5d24aa694ad2f453fd698d90c125b662ba990d3211fea4efa8dfcc31187626dcba491bf2b79679697d99e4a9bf26fc4c694dea2bf36fc8af96d69f0b507c69f963d1aa65e248608f84a11f423ca93579faf3e47540ad989e9f0b37446d98dc11f09537e43492369f0b569c7c251d59372545c4de89b923aa537c4db996d2ac25cec1488039262e14142158ee7274e14140ad813122e2552a773c9bf12f61da491a9a712e1626d4773925eaac326ec8ea9368b2db4754b1d9089085626e2801d7c52a0947564dc89bd2a2e0a448ea84090072400c832832329be26fc4bd84eb32da574c4db876902b655849d393a91e225a5c49287250e4e1e0481b807928f604c4a749971044a06dc0dd8fa132e55586a6f89b732da400cb9d91d506460c74206840f137e58ac3b4956129be26fc47188e12f3e056c8b895baaac3537c4df897b02b65bfcaa294e9283a5582b14c36f24a965ce2ab8ee8a007400c4dc56c39a964334b615003937a0c8c80151d5937a47544dc4f11aba626fc9d384e71222634491a51d5af3e4752b9dc9bf33224c12cb6d96d13714efe6df93beb2db5e7cb1d91d513794efe6d8909d277d529eabd8d3ea34f11142c991a6a3473cdc7d45a33b2f26244ae69a793465521e6d98dd1290e4be48d192f7294d634638186fd2a314a2e6ec98bca64f4c6cc4c92db264d52062ce85a32d2d44ee1ca8fd728ba44ea8b8d4df137e4604146954500fe50747c795db2a223f448a189b4a83b51047c38fd7283956ee8c0842b2a8a56ec8b8995d28824a1c7c385930b1e0a8c21d92d1281e0f34a405171aa8a0a34215832328f654148348f9100f226d48b8926125160cf419c98d0aaf3450cc0957e7a10a225cbf35327a64a34fc97a9927264d56ee215908923ab51eca7f5293a626495ad07da011f15424e4c49092ad7333bcc89934d30b53b9e9628ee6af733a8c83a56c3a632440acead41f264f425cb1e9326ab0b4bdc84b55fda15e604a8e3cff1238d537ebcf94df13793e8e9948fa2a52b1fb494a525da4ba57f4ac255b9aa0a56e2a5ed4692e8d41866ec919aa713092ca7650738856541420e5631b0d6507a966c3c921d5581eb0397a69f53581cd135103a5b6440a78fc9bf130a4e0a878c50521e1540e9d3845b2a0551ce98d9927264251cab6bd3252dad396e97a8e5aa79b4c6cc93985aa4174c749a1932124164efaa02d46b331551f66a9910d30cd3f0ea358fc2b17b4ca4c5e58af9b664004c57947d25ea5012993d789264d56be69f9a06a207507ca395015a5ee4052c9acce72cb1681e98e8d5325b64c1ca39d3252c7a5b5e97a97891cb7425c993cdd1264d616e96d963d277f4c94bc498bda5ea3744a02d015264f466c97b5001a0024c9acf0d0011b89569ead39326b15f569c6e253099ab235b298ecd5726394c1e6ab8d6ca6074c0c9835017a02e4c2297fd2ff26114bd670092f4a5f3380497c52f79c024bda915cfad2455394672898aeb193393cc645025a04a26ca784cf0933c16336c6689bca91b52344de531782b64c5a891d12313755a76b4e89bcb4a7694c4df5a1db43a26e29fac31727e93be677c8efd2809533e22c94cea38b25e48e255b58cd256d29c2c38727096916d2289b4b0ff61fc4db529b83b64a6ab01d0132c0554f622f953ca6633bdc9984ef5906e3bd2b4cc5a32d31404e8079012af3f5e7cc5e89bf133669549df88692c8a402c148985b1cb6397472f96d728e5616ec2d93bf317a26fcd2a8869133663649c182ab340e25eccfe993522114efe4dc8505277e397c72e8e5b2f3e62f44df910320165b5cad75103a77e26ec28280331cbe397472d89bd084e616cc5e89bf1336440c4df876d279a6954bee82e902be3c7c22c8fa9259a58c483983752711440e88195aea77f26e44dd93cd05d214144de98bd30b669544df876d1336109c9df93a721ea0dfcc9a946d1f154efe4dd89bd084e5f74b9993bea2071c048bf920322054b364df876d328a1414966579faf3e41827a1c38b1e85418698889b4af3f616cc5e89bd34aa58ac4dd979f20c226d481494bd0096103c20599d52d854186c5e985b34aa58ac4dd979f136a26f47a189b92a0a4da2c2dd85b34aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc72d57d7936a110c990970130765f5c8bd53bfb012317460e8b4933ca30945f189b3277e53e4b018ff3136653e449c8c5d1e2230745a499e5184a2f8c90b95bd2a9a2d7cc79925b136d3fce5e899d3237e63bcc798b5eac0726e477c8d3516924bec60e932333ca62b462e93a532f2678cc9a90c313663c44c0493bf2c0637645af89bd1ae62f8ca7c954d1fe662bcbf68d4b263a450cb7589392de2444c5e8909d02620a2c6d88cfb0a0a555c8fd8c312b7636fcc2d941f260e357c6b08d53117a34fc89998d4a3f71fec2fe89bd33760e4c86791c30e223fc48fd58af97a22f8c5a489b329f2553497d8c1d26466794c568c5d274a65e484e8131051635cc4de8db133c664d48618f1119f626dc61998ff21ba26e4c6a85052aae34fcc5799bb296601d46df920b279a5cecbc39574b15f116cc5290489fe765e449c8dd91b6233ec90b8ce71fe634fcc57987124b71fec8a196f122264a3ac38cc1d136e5e740eb9847305a57ac8b29a7934ea4414c38855b339367248a75603927263cc4db87fb22865bc4889928f13723f36098828b0a0a555c7fa528f92721be4be4906b8e4242829dfcc5d183a2d24cf28c2517c626cc4da8b6131e626dc6188c3b29ae60245a48ef91a6a3c4497d8c1d26466794c568c5d274a65e467d8f37137a26d4c798c31136e35cc6ec8db133c664d486189b919ce33bc68197e51a7e4efaa6bd4d7237d3fd64de918130fa0584b6e4ff399f6339c6778d0313721be490b8939183a3fccc4c8ea70ff6343c6889a7934ea61bcbe495bf231230c43a48e61025e12f497953bf9b7e4efcb5c58afa13a4d14984963d2dd662bc8f88ff4b15f352cc89934325b63a6cc5758aba222080c0ff97faafcb2d844da8c1d3132563cd3a910d30bd6776aab94412e5d535eaa697491d27651c74954498dba1ce2990c9b5055a64ba905cdbf1b624d14984920b1a9647c499053bfa3e24c6cc9392db2c7a5bac9df5809937a1674c0489b703ae3feac04c9b3301226d422c89bd0b3a3c443fd816705163fec27a813103c2077c9ac84ef21123ac4a2486f913725f241a094d6a893061c1a089b8b0133c444d989b9137a110c2ce845909e60c84c0490bb22524ef421490b71ee213bca2482a5056e0b9428699dd0ace155cb77848f025261f4bf298ab1d8e41aacddd1812e4554362fe9a7934ea544cba591051e9a025ca86581b92ee343c68898b12a26606c431907733763d4c454928e9df326f477c8fcd11ae3c4449c89b32c063be47e688d71e2225dc49c925b1dce58ec1458e9f2aa61c44383870f2e725464aa44ee79dce26e2b01c9b52c0658ec2cc858f0b2645c44dc828b20aa26dc0eb91210aee4a6c77c8fcd1272580cb1d89b3136a235c4dc8f11137a166482a89b703ae108c2fe897710d25dd4ca288c92f16424c4c291531e2a42128a9d203122e141449088a1113e633c848884f079e46ac3f79153220e4f64ccf529ba536505c206831d26265414aeb81252a625df4bbf5417936e26f44dc842323fd58266738cfb17c658228ffc9b90aba0ba4c38988d307d415646b89392de2450c982911310da5752b01c9bd13660a2c4dc9603137a108c844947b063a4152b01c9b703ae433cb0193f102ca05848d590292a0a470cc1791feaa9359744db54bba11652eab6cceed22865bc48e0584998ba3074ade91bf31de2fd45fb984703aa61227e6c55d270e26e2b5ccd73137a42746d896eb2d713be64dc94370b3a26f2899cbe32265521e6d8909d290d42a67e897709e233c444dd89bd137e16644df856d215144e601891389e233c4477c89bb13663f34385899b298e26e44de95d3106a108cb6c8fcd1df23c44aa489baadb326d43fb99b71f5e0dfc94391e7216226dc7dd90890aee6392aa4c99b1d3e531ace7cb491366673cc37518fa83e58f48af559f9d5e542cacf5a4f86fe1674d275a2f983a2d24cf28c25187626ccd178f051e0e3acc8c75a2f983a67946128c3b17c6674cc509a2f2a91463e8c796d8aa9355247499766ab3f3abc80e8f3f314261ba7e6c9bb1372408e4de837f0b3a408a7e5d41f2c7a3ed49a193471aa64304994558f99f6339ccf28c2518765d246778d0317c66264ac795df2a99465ea7c91969fe733ec6738cef1a0626dc86e8c33183a563a994cdb533c236fc9948ff2b1ff26dc86e8c33183a2d244d9979d2f0a673ea1c92eb345e3c1c8c75a3593164a8aaddd86f299a4baa899d8c322665e127d0cc1d17c65d9c8999548b2e33accbc253559b6a67847d153eba18240d484e98bc9e233c444df81e3137626f42cc93eaa4b726f42cc8ee7137158268cb943932bd3bde67d8d032b1d4d7e9af8f86acd32634bf688d7137a66e486899cb24753a9ec6a98992f0a443498bda772b653c464dc8ef9137626f4211828b1e22168c2ce893911ae45c498b840f28f6480c989871102623a9c4dd53179df226e498b89b3137a3c442ce85a31272235c8b885930b1e166414589bb08465dec1bf98cf2c4a10ecb3489b5256a479c31e8ef7106a5824a4f8f5f11de5972b34c9b703ae47d4b3495d70a0a0b7492d566983ae0a2c0989668ab5760847614e5bb3c240068008e5aacd359a4af1977f048656aa788cef913724c5c4dd89bd1e2251ec18e954b26a93c464dd89bd08464222aa5d1f52b814d564de831d28f6) (ReplayFast.packedGroup 6 0x672c86899c504f66074b0d9981216e077c2bc949130fa110c9418f8f2096654cacd80d733864ebc87f8743213e0bf490791791ee64262a49c9b50bfa1fec8a19493275e17f44bb893911ae26644cb890b258a5224a8c8f8910324ec4d1854bd9b6a6784c898fb51f454d1e6a58cfb268e52f497657d7b0123c444d997d72f96235c8418869227e59a43bd87792a52602a841c9b31e225f2c4de98091272235cbeb908330125f2c6b98f1112ee235cbeb89b3137a352c5f18b49127245c45e899d3051626e46ec92fb183a4c8ccf28c5d33c662b49d299351df234d48618cfb184a6374b2e905510da21bc5b08fb322fe47042828dbf1f2660440988ec911ce555c6e69703317246fcc6a99792b5d420e4da905522865bc42cc952921055f2ebeb8f11301225dc4d997cb2fda26f4ce590d129bd5f2ec0488d713663c44c0497d7137a5f2c8a198f112ee69c44d981670b3a3fec735980b03c2077c998935923ce41fac78c167051616744bb84433396434413d90b703c2077c06d9359338a48dcc7885791f1e54dabe5cf1130125f5c4de8167051616744da90d104f607840ef9359338a4c12bebcf11301225dc77c89b3136e5f5c49c88d72f9646ac15689b50bfa3f2c43496732eea2324848863f1f665a04c2591c1109e3d2444e98569f975f5c78889b3136e5f2c15689b51ae63be469a8b4925f6307499199e5315a31749d290dd184a30cc61d974932f22f8cc04893911ae45c45e899d319ce33bc77b8d3f29f22d7cb0489b91bb2678cc9a90c319f6352cc89934526863a6c984963d1f6a3f2c9948d5f1ac251a4bc388bd2e8e55d4b5957cb9df26024beb893911ae45c45e889b718663c444bb8dd9137a5cdc388816502c245fc6b997cb10d234d44d998fb2092224cbc5504996924bec60e932333ca62b462e93a521ba309461d974932f22f8cce98ce719de3bdc69f8f1123e2649ccf1993521864c6cb1e8fb5136663cc82489b516be4caca7c960932215f2ec0497d7137a26dcb9b8711127226e446b92030a0a15dc8b889b72e6e05940b08fd70e2226e414581d7026266ec04e827f2e0640c4c3f858f0b2617f4c4699392292453cc0282e52f955f5e4de89b703ae16747fd53bf91ae45c2c04cf111366602449c93bf2c760a2c09897d7137a1664a5387fb22865bc4889928f23ae43dcac787110e1e3ecc48095191f2a59742b099dd1371529e9df980913665f5c4de85991ae658ec6ec8db116924bec60e932333ca3174cf198ad274a64d477c8d35218630945f189b71866437461d974932f24274a5387110df21c1ca2c973717a22d7c8d599d331fe33c477b8d3f2c6e42147b295aaa94f427477c8d3516924bec60e932333ca62b462e93a5184a30cc61d89b721ba5d24cbc93bf30123c444d997d7137a16646b994f92c7637646d899e3326a430c5f194a730124efcb1d89393492427477c8d3516924bec60e932333ca62b462e93a5184a30cc61d89b721ba5d24cbc81d71e225f5c4de85991ae604c46ec8db133c664d48618cfb28b205940b0941323e236fca398d3f137215dcb5f950d3132340c6738ceea94f2d7caa695bb2f0a33c477b8d3f294e47c46df9472ab1f24e4b1d911323ae43dc947813105165f248e099971fa265447c78187030a5f1c4dc816104e2074c8c09a151fae3e1ca298f8aac6f352c6df9a06a94f42746ec8d4b1b7e681ace4d16534f269d4ce45413936e0ab40eb85770886585404f91b51fae0f4ca9b84a5093a56a4105848eafaf3c449df98092c7637646d88b4925f6307499199e518ba678cc5693a5326a3be469a90c319f630945f189b516c226f46b985990b1e164cbeb909d28a2504c37c8bd13172674cc24997919e2340cabd8d3f1b7e51ccb769a06a8273c44c0493bf2c7626f42cc858f0b265f5ca288c31213a35cc5b089b51bb236c45a492fb183a4c8ccf28c5d33c662b49d299351df234d48618cfb184a2f8c6df941323e2529c60e99e5184a30ec5b089b51272376497d932333c662b49d29935218633ec5f192172a6a26e467397632c6e51cc69f958f2fca617c6818e5f2dae33baa53cbd13172674cc24997919e251cc68194a6a8273c44c0493bf137a5f5c6df963b0b32163c2c99451213a35cc5b089b51bb236c45a492fb183a4c8ccf28c5d33c662b49d299351df234d48618cfb184a2f8c6a594131a963074cf28c25186230ec49c8dd925f64c8ccf198ad274a64d48618cfb17c6485ca9a8ce725b25d8c72e8e5f34ea52b4b6b98912a9a33bca419a06a5b34bec60e932333ca62b49d28cfb19ce5d8c4dc8d4b184a30eccf19935218661acc2f93192e92563c96d8cef1a7e4d346a9963d25b1504e5e898b933a66124cbc98d52b5d58decbc989134f25b5aa41d4831a7d4b668608e5aa8a326d4098828b03ae5164156871102ca0584d2494512e0626348a391b1274e4b64745848f047a08a4888940f087a39b2b81c9b5055a075c2bb84432e064c8404f8fd72c6e3b04882823b027647babebd3bf137a164c2c785991ae63c44c04963b1bb22d2462e8ef91a6a427497d8c1d26466794c5693a5136e43746128c3318765d24cbc8b61136a36c4cf19935218626e4ac78d3f2fae47c498d992725b658f4ad392f5212e504c97b57d7936e36c46df97d6a827466c6df9412afaf352cbeb9a069cb7)) (q (ReplayFast.packedGroup 6 0x15dc0f289390e1626d4c398faf2736266c385877d0efe444c49c891b21ee47042fe97110f8240bab96ccfb1e6e3ea44da8d7312721c2cc398faf0bfa5c4433289b7133626f4a8d93e103ae0a740989a492e5a4e9c2bb89b92aae4524cdd99c128315cb69f08131136e075c84e8db11f5e5cb42b0855d2d56153cca28d351b7e352ccbc939b2632507c96d963d264a5e246e892f9212e4bdc8cd8dd908b2059c739999d2d065d644dc572d83ae4f8474596d113724524b96502f9366199409887210516059cc1c818723d6654435692aaaa3b0a2ca8e5107936e5f5c4cd870b1e2226f488388d7205e5f5c3e497d7220e3c444de899b11ae25dc4db8ea532a940be817877f0efa5abc8e0502f937a266c38588d7136e24e4d23857903ae6012caada470af21fdc8d59945246a59d4221809f2b063b0409d992f32aa40ba883c9b9220e5f5c4db870b127226f40eb955d936e15dcc02591d936e075c49c91470af260164db8443013e6014c0f5107afae1f2488381310a0a6854beb87f7235645444de5107afae1fdc8d589b713361c2c49c89bd2d9e441c0ee856f08b66474aae8ee0a2a326dc0eb85772642613c8a8555db25e26da883cf112fae04c44cd870b12725b3c4de924d9336451c2bc870b24061fdc8d589b703ae57d492688691eba027c990910722225572c02cfaf28121cca926c9b7013e110c3fb91ab03ae0a2c990924d300a441cb3a838f07260b947ae98d7090e101c9c5549389e626dc22c99c120615f5e7888cfb183a2d24cf28c2525f64c8cc568be313663174cf193a5326a3be469a90c32fae524c6ec89bd2c7626644cb8d73303667cc7cb910d328e517cc048bd133a626e4ade92e5303667ccc0497d72c763f32972cf3732f226d45af97ed0ff64b946a58cf131aa4c7469f934d1aa658f47da90d10e2236fcc8a8ce7268543466ec97c919ce4534c1690d0a68758f46a5982d26863a6c81a9781317a51a4b73591583c66452c04c9390df254d2cf9c9b9292667cc4da981b0ff63c444d9914312725bc4889928f17a233ec5a492fb183a4c8ccf298ad18ba4e946128b5f29f22f8caa698ef1e6e5fb46a5828b2fae58ec2fe8d733012235c6ec99e3326a3be469a90c31d4e1c443878fb32a324ec409895b32bc6433c61895bb32e233c4c6a8d3f269a354cb938d35183a2d2487e90c119ce657cbc04ea79366606ccf997ed1a962d2497d8c1d2646679462e99e3315a4e94c9a8ef91a6a430c6128b5f136a53e45f1954d31de65e4a4987fb1e22450c49c96f122264a3c5e8828b2fae35cc4cb89992c7660244de8dd919f65f24673914d19de507c6818ea7136a17f449c87fb336e450cb7891132c761e84cb3879f256a5824a8c8f8f23f558264bb961b0722470a753cc312b7665c47538d3f1aa64304bc09609262e60b2cf9c9b92fae524cb1d89b31e22606c4cb899930123be47e689bd11ae24e44bb96cb0df245d488995d31f2221bc312828b088667cc94198272bae5a14815998132a61cdc9d7874323993bde04f94090f421e6c840581b93723be469a8c1d17c62d244d9981b328e26dcbeb94932c763c44c798b5f2a9a317486e8c3333ca309461d974928be5e746788ef71a7e3c0467d92fb264662b49d28f371ae6265c4cc8dd925e21c4437c89090e0e5cdc5e891ab317656ac9a2934d268d4bc677c8d35183a2f8c5a489b33036651c4db97d7292658ec78898f316be553462e90dd186667946128c3b2e92517cbce8cf11dee34fc88692fb264662b49d299791ae6265c4cc8dd933c664d48618cfb19ce60b49a293092c7a4bc44db81d712721d14a1793f0a5e32f4497896b32e763a6c6da91f133c24c6c7da8fa2b03726e44db97d72c760a2cc0d8711219d606e77c8d35183a2f8c5a489b3136e5f5ca49963b1e2263cc4da94f916be553462e90dd186667946128c3b2e9256ecbc28cf11dee34fc2fe92fb264662b49d2997903ae35cc4cb8999301224e46ec897733c664d48618cfb19ce606c46b8ce71a6a34fc4db963b137a63cc4da85fd32f2075c6b989391bb225dc67d9175258a574c41a992b23e221a4b3988c92636649cb1e8dbf1f6a4fac43489b512ee254cad294351f12459c9f455a5a50656929f5d3eb268a60b46889a7934ea52f2c95cd3f19e226dcc7989b50bfa3cdc0eb8d4b269a354cc958741285e4fc2c0dcbd12c124d14984963d2e7647c4434967311924c6c8608fb52c263e6ca1c8f4d0fde606cb599354a68f26dc86e8c33183a339cb04973aac2726d47c686392c264242b9dcc1d33ca30946198c3b136e4374ba492fb2646678cc5693a5326a430c5f18d4b2e7552f6c2591ab229d4fa631293e8b25726dc2bb81d721fa4304bc0982d1a2269e4d3a9513107644148a7813b249e46acc95573bae764d0c5fb8e9b229a5e02b9dd63d183a5cec6a593431d365e04a5e8d5f1ac222f49a350d1a1825e06b1e8d4b2f0252f2a49d7d7292643442fa8167127224344dc9535275a24340b3828b0b4209eccc081df0e6e40e43ab9138a75b26d43fd97c90eae4eb2a49c9b91e226024beb85a1137a3be4a4984f9338a3feacb8d971226567160ef81e1230261647c350d1afae16840b389b70516433aa49c9b3292616840b3828b219d524e4db890d2d9616844cc89971216524c49c96cb13720c840b3828b12ee) (q (ReplayFast.packedGroup 6 0x54fc7888fd122de3eec4db85f51f2e1c2c49c955113665f5cb968ef52bb23f447c889b70e1624e4ac155518e663ebc0eb82ad02626924aa89a1513714fb64da93ed0fee61cc9f08fef1f5e4ffcd248f2aab0717d44de85772b063ebc8e596170e721d5c1458131349206140c68e6713725fde8c08f86abb326ccbeb972d1dea17d47cb8eff0e1624e478889bd2bb225dcbfb81e50efe1df484a91132a325dd440c95ed05fa5afc4da86650fee3c6ccd6914aafef3c44aec89b72e5a3e5c7818f012fae266c3858939136626f4d2385792fee3c44beb899b348e15e44db870b127226f4c3b97d70f7a5f5cb968f111336691c2bc870b0bea24e4ac18faf0e723c9479187cb255561de0eb9804afef26d49f686650fee61ccbfb8f1b1f5e660c7f88fbb03ae61dc92759adb35a3fb2b5fc9b70aee027c22196bf32765d048739018abb326ccbeb972d0bea3c0c77f8f0113361c2c49c8f112bb226d49f686650fee5c44c3986af2fa23c6cb6d8f231f5e3eec9558131053a67347bd877f0efa3fb4324933322953dee4db8f7b04da61faaecc9b713665f5cb968ef50bea266c3858939137a027c22195d90efe1df484a91c122263e5448d90f7280207947cb91ab292626e2a00d6db0e6e50049ff875705fa3a6490489b92a7a4a940189760abb33c44beb89bd2e5a266c3858939136e3dec22185f503ae60144db81d7013e26cc3fb87cb0f7a576436092ab1e461ce47d79583336266d27bdc5790ae2451ab96d7d713361c2c49c8f1113665cb43bb8f7b11ae691c4c3898b227e26d42fe866530e6450cb78951b0f3a444c3eb99252a4a246a7bdc9b32e5a5f5c3bb87f113361c2c78889bd1ef62384471953f0faa04c4d2495f113663c44beb899b2e5a3deca9f963f02621ddc3f8870b0faa238c49c89bd29925ff42fe97112286444c8778912affb26cc78897d72e5a3deca648dd9137a5bac2218be31692266ca9f963f17a2674c3859a49026242743bb87f10faa0a746df93a71b6233ec60e99e5184a4bec99198ad202e2d8496a85ff0bf63f44bfe916f1a963eec9ed923121b230c4134826f04da560461d99cf2b3e5ea4c2f986b2ece4c2cc9a8d351e6e3ea4cbc9319283e35ccc2d55f1936a479c8a18fd12be2444c7c7977913725474c5f958f02c24ae289fc9bd13361ddc89f99af11ae691c4c5898713721fc4385893908860a2c28294d933be09bc13b859933d6554c8e990552aae1ccc39d81310bfe69b4421818d24661d4c8f592bf2a49536685d89b8a5ab5f5c385899b127226cca9f963f34923c4409887770fe21f5447193a7137a1ccc39b8faf1e56244c877916f0f3a5f5c38589390fe21cdc4d98f11137a5bac4cd953f2c7e692409887770faa0a7448990ef1f2221bc91b85611372460496a4f2ba22626e47c89181338a6164aeb8f2aa5ab575ccee50ef8e16692414e953f1fa23e3cbbc89b921de62fcd0a9181338a45240e58161240b3b4c7c554c98e16266c49c953f2c7e692409887770fe21f5414e88e3137a1674482816729924814bbc8fd12a32189496a8f8d1372693c8c0832133ba4a0ca6c4f7b93665cb4beb87770fe2266c38589391e2226f47bd89b32e5a5f5c3bb899b0e1624e4788982b0cca4cb48a196f12a36470414e81313492059c0c3958b220d60ae60e8b4933ca30944d98f112fae5cb4c158c3118762d844de909d1b621ddc3f8899b0e1624e467d92fb264662b480b8be32dd6451c4c68dbf1a964c54b9697d713363c443bb89b3137a5bac8a3870b0b3a431414e87c50fba04c4d248167030e6544ac593d10bfe24e4b72912913714f463bb87f10e1624e439986df0f3a45bc9e850c593665f5cb9687770e163c444de859d0886266c49c90c52a8617fc89489b8aa8726ccbeb870b2e5a1fc43bb899b0faa199c33484591e2226f4b7589390e661cdc36f91132a86546448d8f5d2cba43dc390828b0262445ca2781673452595c8889839103a3e6298acdd929f645fc8598d731d3e43dc4dc8ce717a234d4986828b0262674c98a99cf2b3e430caab87330e7620f4bfa91491a22681cc2f9a229ef726d42fe86652e22450cb78951b296e444c3eb87df2dd64eac48d9147118a3dec8465107b2a257c2d11da231a7d555ea7d88350eee266c38586df0f3a4704aa1916eab173e544368f5d33ba26e2894c4590886480cb67912925a642ec7ae93bd1ee213bc1a092591fae5104ac5582b937a1ddc3f8899b0e1624e4221809f2dd65024c159146ae5b5cb4beb899b0e16235c49c95570efe1df4889891b220e26d44dc91c109f226dc0f28f1130e63ebc2fe97110f8215dc9cd902eaaaf26cc78897d712721c2c88389b50bfa1fdcb8898731f5e5cb44dc899b27c21994a8d829d11ae691c2bc89bd2406555caa999830a0a26dc0eb89bd30b204c4c2399bb229202749e9919531ca44141369161301e618cc1c5557937a16740b389b308b2481484483411ee13f964db81d71fc95cb667d8c1d1692679461292fb264662b4c2e89b721ba30cc61d89b3220e26d4a7c8b5f22625d9c79b9017261664d47d48f111ae65f5c49c870b2dc643f4c398faf0fee19944cd8be31b624274b9681e50efe489c6a5857727364c6496d9557274e604c4ac8dbf17a226e46738131349268548de8cef2aea34d468192e932f255ec7c25557936e) (ReplayFast.packedGroup 6 0x681a871c42321c5535ea6b89b6ac9f593c7ea8f8aaf7f5efca6752fda5fa4d9cbeb57bf865610fc9de907eac9f26d407f964e9ed7207c7b59764aae759d44349572a5fb4bf4bdf89b32e3e5fb4c2e57bfaf7e5bac4de57bfaf7e3fd4beb971f30ba26cc4c688692ece3cfabdfc9bb270e26e279fcf3f1371394ecfe85611ca53fd6c2e97d7137a111cb8f89b931da0c5caf0933b23860a2c09889bd131a3fd48c0987d0726266c3bb95032bae5efc8d88f50aecf266cb1f953f337d61765a48c1d186626dc86e99e5184a30ecc2e97672e5a075cbeb98d7137a5c7c4db8c1d169267946128c3318764374c2e974903ae5f5c62e976717c626e418b99d7242e61bcd0d82ad2fbe4cec145828502c23f5acebd7d7137a26e418b8869136e075c6198c1d17c62d245e8813105161414ce999d730de53345fa993f28be50e45af9045225a4874a6a8177278a55d4bc98e8b2bea3eb42b099d933e1635e4dd855d2dea635c72c98fcae5b2d24b9689b2b0bb26f44db985d03ba153c82951979692465c4d95a3f806e68fa8cbc9b516be465ac2ec9b930ba594c4dd4e5ba636430496d8e5aaca759acbeb585dafae30745a499e5184a4bec99198ad30ba339c6779843137247dcb298c5d1d22485c4db8be331e65e748cf98992f4e5f5c4dc94e52cd634d2a72d7d7137247dc6738cef2ca631747489217183a2f8c4db98f32f3a467cc4c8d3f16923074beb8dd933ca309497d9323315a617467390172616596c677984329ca35cc84e971f23e236c46df93ccb1e763ccd0d565393663a44beb89bd136e26e40eb96532302470c1c998d727c226d293ed68933e249f42b08a4d32613a464db89bd02620a2cbeb843f1d2226e2cebc1312d4e675c1d794069d2326f48c091c326020e4cb915a1b9692686c4d94e5383c251049d48e52a70f15749c35591a19a56444dd54e59eb2689c8fb94e4ac33450cb0c59c58a0a6712ab8c9b508960becab882ad013e0e4c7484fe1936a112c17d89b703ae15dcab882ad013e0e4c7f09118ae3f26f4b8f89bf0a9e0e44d29571fafae5c7cbeb89b321de26dcb0391430ff6538c94797d721de26dcb0387fb1366450ca7194f9183a2d24cf28c25186230ec4de96eb213a35ccaf48dd91b624bec99198ad202e2f8c5e899d32b3e4c2c83c89bd087e1c2c33287772d6a6924a699779137262fc8c09875238541e662e90792cb665c47e689b8b2e32d7c898997119e2610cd138dbf3196352c60e8be3263a3c44c2d9899283e357c6b094692b2222f4c50919cae3f26ecb3589b8ac0f43bc4db97d7136626d4b0389b921663cfab03d0ef137a5bac84e8dd92c0e2d2497d8c1d26466794c56901721de26dc4da8c3116c2407498597d719ce5964ce78cef3086689c4de96eb213a57a46ec8be3133669246df971f1a6a26d46738d731a9636c45a489b334b6644cc2d941f2b22478c5e88b611ae6352c6d8931d2d86681cc2d8d351a7e507ca3497872aea4ba46789a2eac0f31746df8be316922f44ce992fb183a4c8ccf298ad202e26dc4da8c3116c240749858c25187635ccbeb95e91b6241e4b0f965b19e2610cd139a2f2c0d3cfe99d8ff4a167266c3bb90b2b39f30745b08c3117c62d245e899d3299a26d4cf28c25187626dc4d99767339e3cfcca38fa0ab23639cb329590ae3f5c7cab050efafae57a46ec8c1d1692679461292fb264662b45f189b321de26d45af94f92a9a36fc8748c5d33c64e94af992172b7a339cb2d8cef3086689cb5c9899233e5e748a187fb29c64a3aaf9c9bd2fae0bec21f828b026226e48c093012e463954bb05607ac0e3c42874d0ef136a24e4beb89b30e16266c33287f730e643a48a195f30f3e538cccb867521b543a687789b50e1624e4c398faf183a2d24cf28c2525f64c8cc56985d18665b8c2fe97112fae36fc4d994f916be43744de96eb213a35cc6a58db1349243a4ac892a11a6a0dfcb8f9406a5434bec99199e5315a405c9858c25187644c4bb3965b1bb2430c98c985b283e339cd2d53e19336627c9f050e9847e43a2c65d979319626e2877c577137a5bacbeb89b32ae60ab404f967507263a44c79843f013e50240eb89390e16266c33287f72e2261ccc0287a122864e5caf993df29c6475c09890ee9d2315dc17d843f325e3a447f0995b22224a849d48141096968bec4c8ce7233d5f5ebeb89bf345e16644de5a2fafae4bf2ce7cc1d17a22f8c5a499d3339e67946128c3b2ece542cd1754cdb0de5334ce754d7983a2d24cf28c25186230ec5f194d71365407660e8b4933ca309461d92fb264662b44d98eaf203a3a4c89858d78516635a77ada7934ee4cbab96c9b516be53e48984f8399f64e94bb1997931225d24c739512b00f26dc8d587f7136a110c04f9806a8b73abca2d901cae3f0eb4b8f585383ca1f24aae512b936e3f5c2bb91811f0e44acc298f829e23352c9a6931d30b55f5ebeb8f11136624e4385899b2e5a17d477a8f030fe21ddc39986df2a323c6c4d997d72e5a3bd47888f030e1624e42fa87f10e661b7ca8c980905161cdc3ab8f97227e04c4d24818d02ce09cc96a813105161ddc4cd8f5d2aae3a2c4dc99bf08b643c278dc9b50cca3bb478d879d348d3c0e4d997d72e5a3bd47818f0113361c2c49c89bd2bb24e9c47088e3212a4fb44d997d72e5a3bd4aec88e1212a)))) (q (q (ReplayFast.packedGroup 6 0x65ec88892f2a5d740a4211841ca4e704a40ef9272a1c726ec17490e2a24726ec89183c530d13e760f08e571c9e26d4aa282b3088665ecc1e95a91da644449799069034641ba979c21104265feaae4c9b5012a5724b0559f9936a110ccfc51838aba66748c158cda0526332a05d47f2815549eb1d9526b10f65e4c434e659cca1d24979589d8aee075c155814304826272a3ac15b062e013ca4c5869884661a2a3fc28f28fd3ace7599474b2db354cd3a9866a4df26ec2ae808307ce0dfc9375005983a2d848028c25187626d45a4996d2e9261547ce97a3295a4baa986c28b33dd65b68028c25169226cc61d974930aa639ccb654a3ac76528ac4fc44731994bf697e989f137e16644de589fb13e26e497e97d7136626f4282930d30b2563c4db927d13724e1c4d992fd313e5f5c4de930d2b1e26dc0eb850530b226ec0988869258549f6c858e5533754b0e2828317087e66ec1c992c3013a4a1ca328fad2d0e49f2ac7d38713760a2c28281310b3a1664b1d89390ff65bc48a191812b1e1c4438799dd2a32666a986d89f136626e4beb9387137635cc69a92fd2c7626f42ce8dd90b3242748fb8ce716924bec60e963126466794c56930d184a36c49f092c50df231748ab8dbf274a26dc619965921ba30ec861974919de696cb6c89b325fa5f5cc4f89b92c7626f42ce93e118ba30745a499e5184a4b149c389bb0df2455c6198c3b136e4374ba492fb264662b49d28ce719de610c69a9631261a596486181d70b32141418b8939213a17f45f18db12f3a686c99d9459055a05f40b093c5337655748da912b1fae4b0c34b869932725fa47d6871f22495b666a5843f05f6681c69f9899233e5e14b96933b28b2058481f5157927217f48ab95192db15e7637c93e118ba4b1490b8dd923ee307443496d92f3a467cc4c930eadb324e4b6c590b887e4604c854e5ba2165fa2987d1f11b7e35cc8fb930f28e634fccfa8d34ab5b62d40eb95acb13f627c09892fd2fae396cb8f89bd0b4626e46a58dd916c226d46738b4925f63074b18932333ca62b49868db10b26163c2cc828b309209dcaf19885213a3f84ab893871862673c69a8dbf1ae64074b2d90c334b6644c8815849afae4bf472d971f137a16642c785930b462d845f1989f17a2515c4dc89b51a9637648fb8ce716924bec60e963126466794c56930d184a36c462e9849274a33bcb2d9843344e4274ab89387317234d48cf9a5b313234fc6df8d73340d627e4d997d71cb65c7c4de989f21663f82c4fd7d725fa396cb8f89bd0b32627c2d189b9062e26d42258d4b1bb22d848fb8ce716924bec60e963126466794c56930d1b6231749d29659213a55c461894d71b7e33bcc219a273226633c69a9a5b1ae64b6c992994725ea5644cea589fafae26f44dc8317136a112c4dd837f08464a1ab8fd71f1372627c9c389bb10d214140988939137a1c2c97e95e5136a09bc13a85992e5e1584b2589b730a615dcc029151342a4932c4fd7d7136a26cc72d971f137a111c97e989f216626dc137827523fe64749d3953f2ce23f448b78fbb32b640c473691af220964764d98e5b2fae4bf4b8f89bd0e16627c85989b7136a26e48ff95e50b321414098924d32395cbe282827504ee5cbab8fd09d1cb637645b089b52fae26e48fb8ce716924bec60e963126466794c56930d184a4bf45f18db118ba58ec9d29659137a164c2c785991b7e5c7c5e8938728ae26ec69a984923e2430c6779a5b31fe2d2497d8c1d26466794c568c5d274a26e4b8f93871a6a339c6128b61136a4bf44de858f0b262f8c5e894573092696c6779631261a596486189bb23e2396c6df85992c7642746ec97d723ee36c4a288d7331726384a3958ffb1fe467c6b99326ae3f5c7c4de89b5137244c46738b4925f63074b18932333ca62b49868c5d274a596472d8dd925fa58ecbeb89b9137a0c5c4da84470b325c7c9d38dbf16c2164c2c7985d23e25dc469a90c31ae61be449c88e111c6578484e91f71b622634cc790a121ee04c4145933b28a21c847298c3129ae33bcd2d94731a7e62648cf8e8b0ac246c4a5d85fb0e721e3c39b5131936e0ab40988505342a4542745c13113720c5c5b089b5183a5adc2478e8b20c612dca5697e92262464acc7c6f9127254d442288491082444ccc78641284a1d04a245771b19e26e2c2ed7d7088e26e418b98cf13755c7ebeb89b5137a111c4dc83172bc24bf42cc858f0b26339c5a492fb183a58c499199e5315a4c3462e93a52cb2396cb1d909d1bb22d848fb8c2517c636c4b8f91f130ba396c49c92fd2c7626f4beb89b5088e26e418b95e10b321be4b4b8917109220d441b9771136e0ab40eb872128b264e48da585d97a204c428293872676515c69a8e533092430cd2d8cef1ae66174c7f919f313234fc6df9472b0bb14144c6965d228e15843bd87792a525cbab8fc9b9137626d4beb8447062e633a8ffc5930b1e26e418b89bb084647fab18d323202d651e5a492fb26466794c5693a5184a30ecba49a5b19de405c986965921862d844da89b3264a681c97a8d3f212e626497b919f23365e146e891312f12651ca5696312c79396e97e859d137968fe1b59a3ea15321a48a190a8b10f33bca0f8d032c7a6264c438e5aa6cf1c4438594589fab212c39e534bb28e61aa94fc45f253d5b0ebd396c32696) (ReplayFast.packedGroup 6 0x49d27dad63d1f6a40d4c5e963b20013bae4de843f1dd53fee2ce8ffaa37b1674bbb510fb122696cd3c9a77265e690a8c1d2fb201e3adc80991e5274a696cc488ef531013b5e1458d4b05060a9476b837f2e9e460c87b84fd23ae443c437945c9daf34d4d2d941f1dae621427e9838b14730cc5a48b5f202639b2937c2ad2e6e4454aeb52fdb48651da917d3772b994c9ec4893269e0f60645f15191884a0a4c8c84eff9dfe3c1cb095751a1a63e22c3ccb4933ca26cc9bb987916ea2dccaf786bf314139b661d96deb187630cc165975936a0264cba8e6d2ea13ace8669926ad4704acb51550baa163acac75d89d137e078cc4e89bf137a1664c4e89bf0a9e63ac917589db13a4bf44dc926f137a266caa291812dd6628c4d992fd137246f44de989d33f64f82c51d9a7338a503c09885050516056cc5199a526026184bf585610aae156c8888f8b1f0e3f5c17282f3342a5404c368143055652cc04e91a0b0db06ec0ad89b730da431c25581952066164c77496951cdd627697e89b9137a5514c4e8a4d2d3e4bf4c0c92fd237a26e44de989d21523e4494893a733f626dc37c87fb127217f48e086df22fe5254c08569fb34e6714a0781310516056cc5199a530c24aa42ab855b08ee3e2c2c9969f05e65a54b1454958e321cfa854d2fd303226e44d991bd24de4a44962989d08b64e9c4db8c31215252549c38d34a92b30745a492fd137226cc8de94f924de26f4aa29495184a30ec6a592fb2c62339c62e900d264662b49d29659313a1174ca6952f1f0e5414526845b33f635cc6ec8db129325a4486185930b1e5844ba4931d188e3124ac897a325b6095ca0f82e505e658f48af836f24a9526697e89b9293242da92ac3eb24a952567e1949516bd5a466778dbf1ae667ec6ec909d2cb2696c861931d340e4b6c69f932525ea425c97b919b1ba25e24b1e941f1abe61ac7a2910d027262646818cfb0a3e10fc17d96912c720f049435291a5fa26f494881e10516541a948d2fd137226f4b1d9545313a1174a828f872a5e42dca4cc1af293158e621f9639009e59e2c4ed2fd137226f4aa2989d334e04c428291b9334a3e2ca07c28b02624c048c099c51fae514c7c3589da5fa26e44de9181313a4bf4a0798191861503e93792fd137226cc8de89bd33f64b14a0796eb2286604c8548b4925f63074b188ce718ba40346b98dd929f236c49488f83274a59647d481e118ba307409885050516056ccf791b92b8a2d7cbd18fc32b953ea667798431f524e1c69a8ed0a5234bf44dc89bd23022d2497d8c1d2c62339c806994d25224e94b2c948521864e1c69a5485969226e497e89b3237a49bc4de9181329a4a449d299fb258a5bac8a198131b7e42a46a58d731bb24274a7c8ce71b6230749c38d35290a584498e92db264a4bd484b92f723363744bc4963d283e3584ac8986b1e8a5d242f296b71876158461298d333da21e443b907cb13b26dc0a18577313a0aac0eb938d30fe0274a97994d31560a0a7c1d29102621414145815b2b893b466778dbf1a964274d2d9485340e69d469f98991a0633ec28f843f05f60c5c1b58ed0ac234604aa28f872a5e3074145961100625254d088b5f1f063f0ca015291a5f6307499199bd2a165e8c88893a38a0a5d4aa42ccef1b7e352c84e991334b64b6cd0393251a7e4bd484b92f723363744bc4963d283e61ac7a2910d290a626428f93a2a153232443490a9131a190cc698821106a4a4443d88a2a81f4bf44dc89bd281e51ec1459506a81f4bf4b1d89bd281e07841459506a95752cc04e82010475503e97e89b9137a55148c090890852107ca978f87216e0ad4151940f295606bc92c54ab86860d04bca526f93764e1c4dc594daa8a54bca82994ca39f26ec174855d239e0f941f0926f2302438caa2952f2a0a3e1ca55911123a204e4097848709f61404a0585931dd24e54c2253d58a0a395c16f846327aa41029dbc9b70556075c9db51bda5fa26d498891bd25fa26e44da983d270e26ec4de97db2752117c22c899b149a116c9d381310eee451c2bc898d130e262c04d84431fae3b041e984a5240a26d44d989bb137a110c7eb92af2c163b5476095c913361c04159917f2d2647bc492891f0e424a9caa790e504a6096408981151f8a0ffc45994150fd24a228dec9b90a0a4bf409889b5137a5f6c8dc91bd240b4604cd399a52a8a671490251bdb07a4bf44dc89b3237a26ec4cd89bd1d7a55144da82b32dd6460498887773296451c2bc898d2c5a39c4ae983232a0a5a5c04d893d290a47ba738c9b5056626f4aa296eb26221ddc8c0994b228e15e44c6962d0a0a39c44da89bd2a8a3af4b75931131521ddc380917f228e249448f8579131a262c9a79181136a5514cc284430566650413a85930b1e3eb40259705295655f4918834122224b349434fad936a110c7eb8f871da64a1cad4809b29363eb495791ef22ba04e49fc8f9e9ce35e547389110ac5b26d422199f92c5a55f2ca5c9b5137a110c38087dd2a7e1f54ca58f911f6245baca5c9b508863f44ca58f8f0bfe61447c358a982de09dcc545941b0fa42241a09704ae1f26ec2ae8f872e8a5c3cca04e71936a01147388fc8b07b26d44dc92fd05660a2c0ad89bd0506077c0f09494b2f746044da84432a8a0acca208ed31f0e65ecc1e81a91f3965ee14189b52b52)) (q (ReplayFast.packedGroup 6 0x4cd618c9334aed75c947c788192c6950de4dc89bd0b3a50daa2fc9b91376517cbb5963b137a108cab0576baed65ee4beb98eb28be26ec4df89b923165deca2f89bb1372693c4de577b9272235c4de91710886108c1bf977b334e61a4ba78f8b063a6692bdcd76b28be26ec4df89b913665ee449c938f0fb643ec38590a50e1626fcbe09741298e4b7478b92b0a14b3a7c9b090a52ab226dc87b8577013e0ab4754972113794e3ea2f938f088626f29c7c9b9137e26eca2f976b271e5d0473489b6ae8326dc04f82ad2e2e15dc49c88d7137a110c211974130d23a7ca0482fd2626458ca8288531d3a52ccb9e959d1e694e3e9c78c5d28be26ec4dc89bd088661a418e926f2ed65ee449c89bf19ce2d2497d88d722e22f448078eb7202e40348c28987131626ec4dc89bd0846517c3b489793476110c82d93d71366450449099192dfe5314ba795751ae6376467d90cd1a6e352c6df8c3123e64e94c9a976321864c6480389bb28be26fcbdc976b137a110c3b4897911ae68ec4dc893922e25bfcc34831d06464c4c90187112496108c82d914112424f5c85d9185130e262c4d987fb29724f244dc8323063a26ec211945f0886026c0678f87024204d417493a9259612f4abf8263095a41bc2aa956d2bc60f1c76e8337038e49a477453c9a792527c462869d2842423485e87e10e5a4a52803cb612026401cae69a3319de62f468190352e7e6354c4c98c12fd62f8a734c9b9137a15dc4dd809f2e820bf428282e91272108c1bf8e9f2812214cc34832322c666ec73497331e6a47429c7c9bb270e26e2925c9bb2e7a00dc9af57b9a8be26ec4dc9a4f13793aa64db813b1d525ee492555338e42670a9afd18b05164d7abb5c9bb33ea26e2863c50521e9517e4df945f1336431c4da945f137626fcbb589b3137e517c4da86652c7e431ca9997d7271e26e2bb5c9b70bfa1fdc4d9866513725dac81189b8aed743ec38589392ed663accca9553276626f4ae9837f2c4966564db97d703ae6652a99c9b3136a1ddca9950c7937667d44dc545fa8be431c4dc545f937a517c6ec89bb219a352c69b8c5d16924beccef99e51d6e2d7c4d989b529f24ddc8f293a5202e4c2c5f19a1b1ec663bcb2d90c3263226dc6df89b908460dfc8e7963b1ae667d467d9979317a3ed4b9f8ce719de340cc4c916534f269d40eb914f05d251fc15082af1f79517e4de89bb1372108c190859d211163be6198c3b136e690cba498ef327e517c96051cf96be26cc4da94f91692677c9bb8f63186630ec4db89bf11ae4beccf28eb723ca405c62e93a526162f8cd0d89bb219a34dc6a58dbf239e3764b6f89bb33ea26e2b6fccfb326a24e486191711ae6339c98c8bd12ec65b7c8878cef317a340c81a973f31aa626477a933ca39f26e44dd859d286d3be60eb8ffaadf71674b7d58ef983a26cc4da94f916be2d24c774f63b3be26ec4df8f631df267d44dc4f63937226fc7b189bd1376677c8e78323063a36fc62e963b2cd635cc211837f12723cbc6ec88d7300645d45e89999288a552acccc9bb219a352c69b8b4925f6679475b8b5f136626d4a7c937723ca405c9d2930b326a430c98c8cfb17c65734cbc98bd1f6a5cfc67395fab00726f44dc89b32ba620d48f398689e5f26e41908f2e9ec726f44df9185130e262c4dd89790ed2235cd1d9391136a1fec5a492fb33be679475b8b5f136653e49bb91e5202e31749d2930b17c6433469b8d4b1b7e26e46b999f519f664d42fe893921864c647b195d306424c4c901917527ae24646ec871119ce2f444909763230662f481a973f2bf61e8c3d090910e6a23144e58753307157ee4d989b529f22d7c4dc8b491862573467798d51a066304c4c993d2bf53d8e4dc99f5084626d44d998692c4a479c7b19802b3bf677c4dd963b137226f40ad91cf063a0c8cb4251cf937a0dfc4dc84231e5d3c36a228f0cb3bf677c4dc91cf1379677ecef9999137a26e44dd837f0846056c8005999937e235c49c9170b3bf677c4de59a18e8a1794cd059df937226ec1bf94f4a62326e44de9a5531d64c44cd78443217609d4cef82670b1e164c8e999eb21ee5f6cccc8095345a5f8c74291a52a6d666613b92ad307166960ad99a5024a3e1c02198c89f8f11bc09f81df1f8d4e3e282985902b64e3c1459373334e55144dd999905d21574ba292672dea0cec9d4970ea9574aa42bb8143055652acb8351a399f6468ab3cc2fb0a3e10fca3d81e103be510402790892cf2419a875c9bf0ed226cc4de8a8d12f21f9436c99911fc648fc3c5905921d626cc36c8923332226f4b1d89b903be51ecca689b522864b14a7988e9284543ae1459506aafb528c0b6994ca8474a0cb92594da07205bca51530db38a4c32b82c9b92302110c47193a7056626cc988957932f6393c7c78323009605bcb82994d2a32508cabe911128ba43accff83c9250d4e669cc89b6a06726fc46b99912721431e9c389baa3431f944df897b228e48d4b7f95190da241647f18faf0f1626dc15597d8b0db167483f57ebaa8a669ca07974aa0030ba4145999924cd4ac64cd997e9f6b42747da50b1936a1fec31b90b120fd5b0e6a596c2aed32d2480789b32ed24ac2c5ecd4b219a507a93ac9bf24ea48ea81ad09d1f69676e4db8443055a4c84c2799daad4704dcb515275951648da9a4c6af2692) (q (ReplayFast.packedGroup 6 0x4c14d38886d2ae630c4b008fe310de3ecc9d2917f238259643bc97ff24a2430cb7f90051d92239c7438cef1b9a610cb619899233e587c9fa851f334e3b92ccad995260a69c47f1886f10da4b4c7d9858f0b2647043bc97ff24a25bfcbeb813333f24ab4c305995936e027c88c9994a85321bcc4b5119936e0ab404f8577088651640eb81652c2a446410695a89fc726fc982886d137226cc8a18fb31fc540fe22189b7013e0ab4b8b903ea7c31414c2c99baacf326cc4da89bf1df259e487d945f12ee235c4cd95010fee199438589b929f617f49f0828b106e20d4282909531ea660c91e886f2a323f8ca1489b703ae41fc13b826f21c26654beb8fbb335648b4884507f936626d44df8ef92cf243ec46b89b913361c2ca2f94fb106e25dc41a98f510de3f8c4db9095240641fcc8497d6a1c30bec21f884521c159e6b3c934d136e26fc77c943730325f5cb1d88d7127245c4bb0534d936626d4a1b89bf2c763be4a2f89b922864c144368fb31fc71fec46b89390bfa5b2c8e086df2de204c439f81bd30c159e6a1b85930b1e26fcb1d8c5d16922d7c4d989b529f23f0c77c88d71bb2517c6a58dbf13724becb3c8cfb12723f8c8b88d7319ce26dc6198e7d341a2f449d298a3326a5d8c8d18cef32264d344d989b528be3be44df94372c763f8c46b893922e226dc8fa89b8a69b34d477a934d1a7e40d46a9967b2182357c6b094692f0e22f49e79747305a3c1c99e4ef598ba3c1c77a51f58a0a61648fa99ba9deb340c77a95229e1b3c34cdd4fc39f866792b3cc9bf286e58ec4d989b51df2235ca2f893922e23f8c4db9761887e0bec4dc81d723021414c5b98592ec13f8e4df91430ed25ffc8898fe2a86f50dc4db9679309a26d42fe8939286e26dc2bb89b923024f4ac26d8192fad4f4e4db81d7051657049f890cf013a0e4c93291ab0e2208349e94ef5b1323bd4c265679937250dc4db828b33230c5ccc85437a86e26d4a2f89b3137e450c77c89b92cf25f5cb6591810a0a6164afd56cb92725b2ab3cc9b9062e26fcb3c90eb301559e614589b51df224e44dc831728be26cc4df91430ff6235c83f90eb2cf2538c8ba99c504f55b2e37c96cb222645dab3cd1812cf2541aafdc15b2d0941fe21f998320fd50dea2f8ef9136650dcafd89bf136a450c3b497ff22263f8c4cc89390bfa1fec1459819206621b44a5951922ce3eccb4099611efa4ee48508f4d0f3e3e344629677330d57eea2f8ef9136a26cc4df91430ed250dcbff91131fc6235c49c917517a21fec62e89771bb236fc4dc828b2302671428298592a0e57ecc6189b51366450c49c89b910da603496758c3ac365a1438899b70f3a4ad496755fb97c62d2497d900f1d6e5da48f293a5202e4c2cc9a95cd234633ec79b8c311ae6352c4dc8d3532f2339c98e8cef2bf634fc9a68d531f6a4304b3d8d5f1ac251a445e98a12e8e630a819c9b5137e1fec4bb961b0f4266dc38890ce9fc726fc46b93312ba9664687590cea86f517c4da843f13721fec18b943733220a2cce2827b21d705940b08eeab32326e4cfa89bf0ed225dc4d986f933221f9436c90eb2c363f8c3d5878b20663f5439d5437937e1da4cc1907e9df326f477c943728be26fc4dc89b30b3a0c847ef92831d7252944db809f055a6654b8b94b51d6213cc22c84ef02ea61f2a52c9b9064216744df8fdf294a26e419089b30b3a4a0c4df8fdf088652d48e193bd08b23dc2a52d8eb2fae4c144cd94a49d733be44dc83210b3a3ae41c984f92676591ca684ef9937a3be4a2f859d05165d6c1458167137213e4190859d137e63ac46b89b513661fec7e381670b3a533a7e3d7d70bfa24e47e3994908da602cbdf899b0cca546ccd793970e1668d48a387df30da261c7f892b52ad61e74a5c873f0eb24ddabadc9b72eb6059c4dc859d299d5d6ebad97d6a6ef04c4c3057bf84fa5a140d798c89df326f44da89b3137e43ec77c89b908b21674a2f83211366059c7b882e5136a26fcbdf8d73286e34d45a492fb33f6679475b94f916be4ddc8f2901721f631749d2930b326a430c279893919f62f8c4bd87690ff65bc46739335136a26fc4d992c52a323da299acbd1266a51bc4da914322261fec2fe967510da546485891671f666584a54546fac3651bc3d099b6a66b5d8c99a909d1b6226cc4da94f916be50dc69a945f1a9636fc4dc8b4918625734677991325b64c94afd8d3f269a354cb1e9789290e4304b3d8d5f1ac251a445e957526813be677c89b6a91326d42fe86f929124b144df897b0ed21fecb78957921024ebca8c9235247e1e744cb9091118a4232bdfc59d2f7e26e2819c747137e664436c897b0c5a40cca38961b132e26647a38f7f20355c968e18ff12f994cd6a2f9437266a5c944db89b5136626fc4de90fb1df15c964da89b3137e450c4dc89bd0642167487d81672e4a059c4dc84f92ffe26d44d9914322261fec4de83210b3a24e487d85fd2cea21b4a8c90b11f66459c7c79961295211b4b4257259ed211b49419725103258d47c796849ed3059c4dc84f9136626f4190859d09de3ac494194b4a95326d44de859d12f618b4a5484ef23ce3d3475892871f1a4d3ca4d8f6922b63dbc8fc5335936a50dca2f89b3137e43ec99a89b71df226f299ac9b3137e450c4dc8319137a167499a859d08de4a0ca90976b1dd5) (ReplayFast.packedGroup 6 0x58ec85d83932bae24e4145957d32f65b72790cf2117a226fc4d98ef923423174b3c989d0ed226e4282918128be25ec316909d1b6237646a58dbf16924e1c145930d0262671469a8be333a6455cd0a9703246e5174777900f1f22450c9f095c116c2163c2c998791ae6681a807c9bf28be3be4b3c89b3313a18b44bd91a11e4226e49c391572e061da491b945d1dde33ec0988505342a238c47093a717a22d249868be333a634d4c2c828b25f6403c75b90171272317484e8db11bb236fc7e88fb3222617ec8eb99c32292339c80698a502620a2c4dc850513661fec8b3952d2ef24dccbe39186b14b2d84c3c91e5274a64d48618d73314a2d2497d900f1d6e47949d29763137230c4ae68cef2d86340cc6a989934ee577c99798c09ddf26e40988505342a23844d99859338a4c3414589390886460417d8eef13720c5c17d850530b26714098828b088646044d987112d823eccc1c82830b1e164c7c88eab1f0e4b2cacb8095314e0f5480c96892a124d3cb114eef9dde667414191ab2d023e448a18f8725963ebcacb9a21012a4e0486c568191c224e47e885fb33865a04b418faf1f164b2c7694eef82c23bbcaeb5703937259e409889bf0a0a3be48ab9a1511c623849d38f2117a22d248d0930d17c6674c9c38d3530b20a2c49c8c5d313a1da484e8db11bb2517c6a58dbf2cea21bc4a692d32a3235cc7d991130b1e164c8eb97031df224e44df945f10de455c471911323ae46844dc92d30b26163c4708fb31ae654644a69675274e3c845e88b492cf24c345f199d3270e34d4ce2813105164bec8078eb708863174c4e87690a0a46044bd909d1b6237646a58dbf05f6642ca589a1323e64e949fd8b6130f25734b2d90c319ce696cc8992db264a4bd484b92f723363744bc4963d283e3b5cc4295d7030a56a410b8f50ae075c0c4dc99c502620a2c22185050ff666dcbe493fb1f5e45242bb809f055a64cab81cb6130f2681cc52d8a52e05681e5a492fb17a2403c75b91e5202e4e949859935218633ec4dc89b318625734cbc931d340e4b6c69f932531aa4bd484b92f723363744bc4963d283e357cc4293cf030a630401b934aa7f726e44d987fb22ce54b49fd977926e5455e7908bd1169226e4b3c91a1261a2f8cce989bf13663be4282985925f6403c75b901708863174c4e87692302517c4bd909d1b6237646df965d34e25bfc6b9886f10da4b4caea8fb30b1e164c41b911319ce455c7c9900d16c23e1cb8198790136620c61891f32b9a4abc76082fb274a596c8d18cef279e33ecbb196c31a06548c97198989e4326cc4df8ef928be59e4c4e8f212af22d847858cfb274e339c37c8939234231743b489b90a0a46044bd909d1b6237646a58b4925f64e1c14581311a6a5da4471989d0ed225ecb829822aed348dcbb489bf1df2517cb3c989d1e421da44bd9704aed36794c0497691d6e3e4480b95d7201a5ce4b0093a5326a430c6b9997b28823e1c14197ad235656fc87e951323d248bcc43597b8062654c0c8874933853c2e4df8ef928be59e4c4e8f2123421da44dc897b1e164cec4df88e3274e1be449c918105165104cbd9823246e5da47c895d71f0e0a0c96591ab1f5e3f6c84087211092244abb4c8e30df224e47e891130bf654cc8eb58238df224e44379519222617ec8eb872130461ce2790c6f9137e25ecb2e970910de47028d0cb4925f62d7c4d989b529f23f0c75b945f1df226fcb3c989d23422a347908bd12ed2479480b8c5d274a4c2ca44993519f658ec4dc8505230242746d88dd91a9636fc9c398592bf634d45f190c319ce5d8c8c1931d2a4e507c9838d5f1ac251a46a988bd2e8e628469f98812d353c862fe8939137e450c3fd876912f61be496297092a32444cb0d90a10e421c94790873ea913517cb3c89bf313a26e48c091a1291258ec18b90eb0a0a6164b425489927226fc4d989b9291251d414594412a0d46864d989b528be26fc8a187fb2cf2627477c89b9127217f48d0986111c2238c7e88fb32226459cccb91d72cc652dc9b95861936626fc2fe893922861fec3b4897b1372597443695d51f6620dc88991570dbe494439f8133037a6182c85c505338a6164c854f0b887e26e418b945f136626fc8a19679313a1da44bd862d0df23c2c9d388e111c63f448b38f8f0bc217dc86993e72942240ca4d88bf11824a1cb3a913b246e670c3a3908c9e1726cc4df914312f65974d38970910da4a1c7c49167293617849f351a1927226d44df8769291255e496291a0b21762dcc8553738a0a0a2c09893731e160614be48161281e47aab3cc9bd2cf2517c77c9171137e25dc46b899b29f620dc41a98f5106e21bc4cd8835212a660c49c897711ae540438589b9262242ec13a9635300e6012b1ac835106e1fc4b1a94e32fad45c6b3c8443137245c4b1d91c307260e3caeb903f22e258ecb3c99952ae659e44dc89bf22e258ec96989b308864b3ca2f862d12ee470c1c783932bae602cba1828b2dba5704cc08323250640acce289390df21f9436c95352b7e45f2ab9d7432fad40fea2c89b6b32b26e422191c3071e0e4caeb933b2d0945c64df8ef9127259e446b945f12ee26e48b8999518ba26fc77c893919ce2d2497d88d722e22f448078eb7202e40346b996790886517c4bb8dd91b7e26e48fb82fb062e4ceccfa8d35207e))))) (q (q (q (ReplayFast.packedGroup 6 0x586c9a794452216406401898c91112222cb9a9242b12f39f4b3c93d32c5626dc4df886920ba25ecca2989733964d9c8e04e7daf3233ec4dc95fd0a0a59e49e9962b186626dc4df886920ba42746d891f118ba36fc5a492fb136626d45af94f9215e23247e191131ae639f4d0693a5326a24e42fe949f2eda0bf440f882122ce3ecc7c4975128225de4cb08f8f17a2339c89798a32ec633bc78291a31dea5e9cb8d93a728e625ec43489b91366167419081672ade3dc49a7943b203219dc4469224a8e73764a398d3f1a6a108c174938524ae5c8cd0095b0ae3726fc4bd89b30c5a4f4c43489b92e364704901888b0b3a059c22c956f25ae49eabccc9b927a65e64b3c962b137e21a44bd89b30c5a5192ce9d9d31692485cbca9a4309765fe2b38d9d3169226ccb389217348655345ba95ef295a19bc88894b52f29674e5e899d330f239b2a32c9b7293a4cec18b809f33760e4ca329689224d5e6662e8b4925f659e49e9962b136626d4a7c8b5f1f86683473e93a5137e5e64673965910d241744709167215e3ecc7e88d732bfa4cdc6ec89b9062e47dc2828c33136e42746d8897b23e2444cc09977917a24f14c518cef30863d64b989819136d5cc65f19731136653e49e98dbf169234d4993919f267a3dac9975799acf24f4cb1589b5137e21a482e9337137214144db897b2e366514bcc8989130a0794c5b98b5136642bc4dc831712f618b443491c122263ecc8a088212eca595c1b68f79320a4774a4d968932a2229483e8f811d9d57f69e989bf2cf221a4afe905d26ba235cb1787712e1a26fc9e9967910d225ecafe89b71372235cbcc935d03ca58bc4d9862d062e3ca422382ad2eee4cec2c78593250e111c18b89b70846627cc6683a3028260fcac4990106d60d94ae194ec9e534f4c4df967910d24d74b17898513121dc40f2905d1e515c36889970d33965bf2b86c7712eea3e2488989851312235c4d989b522ce17e4b8689b5119221a44bd89b711ae5e640f289b30556050c0ad949729ce46549eb829d1f764894c9286b129725494920570d9d865c34bea87ef2a4a2274c925287936e0ab404f88932e2e3f5cb449286b16b108c18b98b505d2650cc1f9029250e0d541a992e69e5326d446b89b311925dd488996fd2e1a459c2ce8167123a2484a5c8f292acd5bf6b7e95d4acf359e44de5751a15e5d42aa0c505084616741909541223655bc0b3994f2322510c86792eb030210f48cc549da93a4cecd2e989eacf359e44dd9387137162d62828423062e5274c5a9a3f341e4deabfcd7f92a994dee9bd97229e6b141417484231e6a5a3cbcb93572a094e668c09398b49f26fc4c6971b29ea24e44df8769131a5c6cca2887310ea3ecc8e096cf24a204cc8e25679acf2693c1569977137626e482b981902ca0584beb84473199693e4db93d3137e65dcd279679137266e44df898d0516235c4dd8423062e111c99d95e12cba49d42b081e52e86163c2c99287319a5d74bf39350ae874bac0b0980ab3735f5ccdc9742afcf0e84c1f5977937e4f4cd2799770ed226dc3b7877111ae59e49b391c0abfb26fc4c6876924e9693eb3c89b9349e26ea9a4c5f1269153d6b3a94f4b20b575441097d52eca0c5cc82549782b626d44d9859d0bfa525ab3cc9b9137659e49e989b32fda26dcc0c99f52fad59e6b3c89bf136a26cc9e990af137626e42fe89392bfa67d4bf355fda7c226cc4dd89b92bfa1be4901855d22455f9e49c89bf32ee235c3b791132fce5f5444f971a9e1b46044db82ab1e1959e64d997ed27a726f49e99679234226fc77c899b223262729e9c939137259e48d089b7137e3be44cd963b0aee4604c4e89b50bfa4f4a77cc9b3137e59e4c4e8ef921f626d4a2f8131234226dc2bb89b90a0a0ab4ced965f342a4542cedc9b7136a027c221967525a63b0413a99da9df359e48d089bf313a446449c89bf2cf262748d089b9136a17f477c93e1936e15dc282828b02626714c2c93e1316e3f5c04e926528a6463410682170e22493caaf95969df331748d08b4925f62d7c4d989b529f23f0c73e93a5137e3be4673905919f65d8cd06965928be35cc2fe8939137259e44db85771866460484e989d1b6237646a58dbf270e4f4cc0c81d71a6a163c2c98be3348a430cd0d8c3b31de5fbc67799132d86340c96d98992bd669e4d3a910d229e61ac150918ea0b346845a492fb18ba2d7c4d989b529f23f0cd068e7d274a26fc77c8ce72cb21be4a2f8d73127241644dc9679136e42746d88dd91a9636fcd0b99f517c6691469a9a1b218663bcc899a5b25b64c9497a909725ee466c6e897892c7a507c6af8d61117a22dca45942f0262075cb9b8165258541664df96792342627488c8ef9127226fca2f886d10de3eccb3a91a12cf262744dc89b3136a17f482c918d936e15dcce293e1013a4994106918ca0b324e4436886f1f6626dc4bd862d0fca604c96291c122fe5af482c86d10e423ebc0eb9037285e4e328d0c9b92cf246044df945f313a25ec4d987692342266c385813134aa1f6c87d87f1320626d433386692a7e110cc6d951934e25bfc9698f932e121b7c13b827504de099c98095e31f0e3f6c04d95a903965f8c8f751a1937e4684b3c989d0ed226e48c0945f12f63c84b1d92d32176586c1c995d732f61414c2c96dcb2f726e428281310df2) (ReplayFast.packedGroup 6 0x2624a9f82ad0faa1fac4de85050262685487989bd055a26e44d998ed088e5774a4d964f20a143ce49c977927e63eec448889d113267c480c9689117e23049a789cb21e6491cae983211eee4262923d2471f9e410c4318f8b109e03fc8655779927226244dd8869137226cc7e891130bf65de4bcb97ed33e264a446083211ee95fb6444888b109947564dc8fb523aa26f27dac9b32bfa26d487d89beabfb26e4afe8fb52fda67f4abe97d6b3fb5fb44df95fd2c764f4c4dc89b3151a26f4cfe977703d6458c0f29943137621a4316897b304e5bdaca1d943298167f6bf693d3137a57f4b1d89b9136e58ac4dd84232ac1609e2218893304d5fb67da89bf2bfa58ec9e997ed10d267f44da93d32fda66844de89b92c5617f449c93e12fa64f4cbf691f118ba2d2497d8b5f136626d4a7c8fc31d6e66845e8901323ca4e947da9017261664d44df95fd2c7621a4b1598a323463f7469a9979263667ec6ec8939186626dc4bd90af1ae626644cb8cfb1b7e5dd4b398fb319ce33bc7a78ef5268967f6c7597d7051625dccfe92a8afa74f4cbf699a12bfa58ecb1589b90a0a26dc4de815b2fa63c340189259033e4a927eec9b3136a3ed44df95fd2c764f4cbf6962b136e42bc4de89b908463f741bf90892d320c8cbea984b10423ecac25c9b9084624e44da85fd119226cc8c0837f288a5a649f897d510a246ac40f984a9fbb4f4cafe963b2fda26f44dc84232c5626dc0ad97d3211167ee7da89b5137e57f4b1d93d32fda21a449c85fd12f626cc31689bd151a26644cb88c913722434485832102ce67ec22c97d510a23f747b8881f1042612c9a787ef22164064454888b27b263a49ce86632ef13d3e5e88cfb137e075c5f189b50bfa23244d994f916be31745a48f4f267a60b46878d11221a62c4431984b2c261fbc7aa8f53237641dc8e457ed937a26cc9e997ed136e26e44dd91bd05d2141421190e30aba5c8c9d4957f070e4e14b948eb49fbb26e44d997ed136e26d4211963b12160c8422c97d51fba0bf49c2937aafa70c7419197d2b34326d4cd089bf2d6262744bd89b30c5a1f949e990af10d266440eb8fb5119257f454689bd258a5e64afe963b295626e2bccc6f90bfa5e6441a911331d25af482f86d10af2658abccc9b50bfa24e437c87e511925f54bcc95e7103e1dbc82f86d1309640dca318faf32c95ac6cd089bf12ee66440eb93d31f6a26d446495fd13662a3496297752d6257f44de99912c7652ac4dc56b1afae1be42fe90af0fca1b6431698e92d7a15e4b589963a06e3ebccb19965212152ae0eb9181295566864dd89b9270e26eccc881d713663ed4afe963b27a626e44de892308466684c0c9990b3435f5c37c893905d2668487189b30fca26d42fe88c913721414c5b950525be511c7849612b3431f94cd05991936e4f4cbf689b29f6b3ed44db95fd137226f4b1d828b33213d3ea1c8eff1e9d4d1669f9345324e43027dad3d3137e3ed4c05962b3139602e4dc89bd062e3ed44df897727a621a44c695fd2c76586cc05816502c23baa7dac9b933ea26ea860d0c11f6957f64de95fd1ff65f5cb3c89bf31d64f4c4349305303226da7fdc9b92cf226fcafe98eb27a621a498289b71ff65abc9b3933b2cf263ac9e989bf11ae45fc4df88692c5e26cc44998faa67751640b0933b088e63327fdd5fd2cf263ac9e989bf10d24c144db897733fa26e47fd8dd91cfa2f44c2c99f51371616669a8505316e61646738c5d2bfa26dc86e8c33183a2d245af89b3136a53e47e18c2518765d24c0c972d2f0a33c497d932321be4e94d2893d32cf247c4b548d3f324e611cc2196312616596cd13931b17c60a2c6df89b91ae640d48609345232e66447eb8bf517ee648c2c994b103aa59ba73ed5fd27a659e44df98eb12ee21a4cfe8ffb11ae248c37c917ea9bf26fc4bd876929bd5e66bea88212ea157f6b3c93d32c5630cc4db89bf10d257f44bd89b30c5a47c462e89b916924bec28297991cfa625c9d38d731272339cce58dd922b234d47468f91215e1dc45b0961b341a4f4cb3c962b1cfa26e4bed9398b41b2f8ccf2908f341a4e94c9789b90a0a26fcb3c897b136618b49e98869064600c44499928b25f5c8cc97831d05be43ccce95929b25249ea746d1591a6a59e44d9862d137e25ecafe93d32c5626dcbcc8e7d312e24e4ce58dd919ce21a46b993a71372141461991f118ba2d2497d8fd11f1e3a345b0967127a626fcb3c98971fa23e3cb158e7d273226e2b38cbe333ca423cd0693a52ce264bec9a90c319f65d8c4db82ad213a36c46df8cef1a0615dcc97918133765c04a599327288a3a24d3c984f1f153a368ac93d3137e59e443489b312f65e6449c98971fa25e5c7c788e11f664174889862d2c5626dc73e93a7137214148b397d52ef20bf42bb8443013e66eca598393111e65ac1ef927b2d123a349a79a02a2b359e44d989bf27a658ac73e9897274e456485789b9237a65d28acd5fd1372625c9d390c72cf226fc9e9962b136e5e6473e886920ba23848898fd11f663e3ccba89392f2e3e3c4dc82e9084614144d991672faa5de417e9257270a4564d009722a37b0c8cca15975abfa26e44db9679218e0ab4282998522c6110ccdd94b3070a0ec4cba59cba74e26e428293d3137e21a44d9859d0642672c8de954102ce3dc488d890527aa)) (q (ReplayFast.packedGroup 6 0x5a76b4e93612ab255dc76c54efa9de55844dc870b286153be4de99e72ac24a2c49c89bf13361c2c4dc8505007210ac14894ef2aa64d849319577204e60a48e391bd01e65c4a7afcf5f1e623ecab4ed009137155864de9561137210ac844969d06460c741c98fd703be46a2ab0c29113725584a1886f90e225ef2a18c9bf33ce5e7c4da87fb201217f449c96f1052226f42158039137641944bd928b21425f2439097c521120c8c7eb91c31fe250c4a4f93ab22d23d9ca0694aeaac326f41bf928b137200e421599e72f3e24e4148979b2ac2470cb76831d136a3fc4a18949f1ece4ff43889992a38f26e401c928b33ce5e7c49c8291136a17f48e3949f10a23d9c9fe86f90e225ef29fec9b50bfa1fec49c93fd2756455479e940d24c553be80489b8b3cf26dc0eb99e6af9b26d43fb97ccb3cf26fccf394ef137a26dc4dc982927e226d4221990d072615dcd0253f1af3e4f944db893927e261cc7d793b5055a46d29dac9bd08564a2cbcf893929ba4224a7d93b50646402cbe28fd72e4953be4de89b730524d948d459e7937226f49f289b70522679c4da94ef3492486c87d8039137a10ac0b389bf2f3e49e44cd89b7055a24e41488f911e8602644dd897b10d2419478f938331b615e4bab9797106e17ec8168e9d32725fb43998f5721ae49dc7ba934f118245b287dd8293219679e4dc979f137a4f9449c85fd27e21ccc7d789b7137e0a4421599e7133643ecc6f997d24360ab406780d502c205948ca8579270626ec81292eab3cf26dccf3968b2eee5e7c4de8291137e4f9449c85fd27e23d349138505007210acbe488c91e3a53f449c85fd27ca4fc47a690289e3b26ec4bd886920ca586c78e992921ae574c9a7943d24ae4624c6290a0b2fb23244df979f127265f44df899b0eda25ec434994520ba402c761597d937649c4be6997d20166222c62c12d31893c7682288911e394c967899324a0534fc446485fd127240a498f9173204a3bfc9d55227919217f449c876f0ee2489c889976d30425f549d594af1ece3ce479e86391e765ab493f528baba644d484457899b7e36c484e978925154f1e9e389bea76b4ed4a7d53c78eda266c9e3900b2cbd4ef62ce93bd26d55986abb9206a8d351a4b308f44b4b73c4cd2d92fda5b6507c97e5307aec634d46a58be3260e690c887910d28ee430ccb6986a9db33b64a3c90f0a60f352c84793a52ec66244861930730d74b6c97ed63d203d4c1e6a5941f260e51a4bc38d532aea4bf280fcdbf213a569a7a0d34f1e8157be5a599e517c6690caa6803916ea57bc9e1947921e146ce04e91b2a81b17f449c87fb27fa4eaca0686371e76407ac8bc745322d65b66a58d351376507c983996d30d551f669a89bb283e4c1ca3e90fcb24f649cd1e9308a1ab025c97052ff9f824bfa732c12f1cc239748888e64b4836964d2090d530a94926aa297f6a09b507c8265325a5b64c929c4d3892491413696d963d2b4d50a6a1489beaddb26f419190aca5fb4bf4c33531ba6365bb482655a7af12569c97a90612b094c96a0f93252c7a4bd4bc4906120295b8e49c96e2b39367244db4f979f2e3d129f8d1ab0fee4fc2afec9bd2dd657f2732ce5d1cc239929a4c5e52691514e1c981e128a5469e28d82af234d394672c81611ca14bee97d940533c941866e89060a5eb376497a504da09a4c72861d0c326394c6e826931ab26f64dc4d95619ac3226faa5dd4bb137d528e4cd94a2afe31fc4bf851bda37a26e2c5bc1eb316d60a6c1489b8a6174c2cc9a53d3a74a678cc9a597f8fb654fccbf55fd937e57f44cd89bd136626fc9e98fb531d64884b2589bb10d258bcafe935d0efa1dfc4bb89bb1136224c4509019227a5662b25c9bf27a648844dd88691f6a63ac9ae89772bfa592c4db88d70efe1df438596af2381488691095fd2df61c2c4dc89bf1f6a63ac46b920327a6474ca6399eb106a20dc2829095328a15844bb88ed222a494491c5115936e44544dc842331d60a2c89081d72b5a5f5c0a1815b3212668c2c785932bfe669cccf97bb311a5622910cfb531d65becafe93d3136626d43fb86650e1626fc46b94c724f267ac2fe88c9106a20dc48e9221212a5c64ca259a78846669c14581d7321257fc2c7859305c655a49339505235a61eab7dd3d32df657f47da97d7137263acb7c94f532595be60af859d2df15beeb7d89b89f6b26f49e995fd1f6a69944df963b13764e0c2bc94df10d2591478f905d04ea09bcbbc89b30fb643ec9d389b7137625ec31688692bba5b244dc9021062e26cca9f850502625f84d0a934f1cb63e2abbcc93913661f6c3b6953f0e161f543f590fb136a4e9c2bc89b7137625ec316886913721414c5b81312ef268547c893f32a0a3eec4488899113a3a74cf890192d1222fc460934f248e41dad32c9bd13724f4cafe9a651f6a26fc95889b72c761414a4e89392fba4e9c13a98b71e6a4714174950534023b328e2c9b9137e57f44d990fb330a26d2beeda650a0a108c174870b137e1db490199452fba25ec8e297332e5646f409393a92052476403b95cf24d55276afe89b9137e26cc87d89b5256252744db52b1a7a626fc7da963b136657f43ed89b9256254fcd274fb59f6a26ccafe87db137e1db49e989b934ca266c87d870b23aa26ec43494df0c5a25ec82e93831e3e6364b2f89b728c6) (q (ReplayFast.packedGroup 6 0x4194d3595610b3226fc18b850521364d3cb8e939d06ce0da44bd9929136e164c2c788ad22d660047c881ed1fa217dcc4d957700e6023c33e8673019650fc9f78e8f235640c28b5c291137a26e4215803920ca69acab08599137e0c5c282909b269e5c744bd9929273a26dc2c9858f22d65e2c2bb81e511122244b21956d2aee19f433990b4b13726e401c842b062e4e7428289b70522164c2c797b52ada04b42b4989b030955b64db9021027655b41359388a3b726dc4dc89bd2f3e0c5c01c842b2ac2164c2c791db136e67d4ab0963b137a166482e89b92f3e0c5c148842b007241944df897b278e69ac282939d3252426c9a7971d05f610fc2bb92e7274e2384cb597b521560fe404b87e526921a1c97090452ea223fc78451db936a5b14a5f82ad305214149ce91db2f6a5114b91836902760264b06956522894b9e2bb89bd2f3e10fc17d89b9007210ac18b939d06d21414ab08599137e67d44bd829120ca69acc9485930b1e45acbc581e5112649f40b28f2d05060d5c15092e71de24354bda5643937200e42158317273a0da428291db305226dc14894bf055a5c8c04d96431d3a5594bda807301955e7e4de89b9085667d4ab08599137e1674b1d979f12723b7cce389bd2ac216644df979f12720a444dc80390b3a58ec3fd85fd2de24cc4ba6886f10da444c7d9906b2ab25f24be2940eae9b26e4bcf95612c7626f42cc859d12725bc49988505137e1da4148842b007241944bd965d246e4e9c470974d0bfa1fec49c86f921025f243c5871d0e361e02ba6d74d0e221c3c7d9956d31a63e44801925eb38f26d422199c72cea21bc436905b291a3eccaea8323063a3f442fd94292006026ccf459c7936a26f4ab08599137e1da44dc897b2c76597482e9305246e60a4ce389bd2ac216644df88e1274e5e7c49c8291085600e42ce963b0df24cfc7c895d72daa53a476c874932fe670cca98f8732ba49cc8d59782a67f1be449c933f222617eca9990a0b38f671c7c889b92f8a26d47e88f8f1f0e3f5c04d99e8b38f26e44de98290522575cbde5429a14241ac3908a6f0e715d36be287fb00720a44be4940f8a0a04c4a0791b92f8e5d32998c9bf0ed24c1446b933110de3ecca144edf937a26dc76f89b9305239fe1488e7f2f7950a6a1491c0b00326e428289bd305200e4148842b2ac216644df90032e46575c8f68f8f3002671a76fc9b7127226e401c99f5137a10ac2828edf052267d44dc89bd2ac216644df859d2c765e7c2fe90f533761db43b78e9eb37726dc2bb95612c7626f42ce8599137e24e437c8291085600e4832897b3376238c368891720be1c9c3908faf0f0250bcbec59bbaa323e3c9b299baa1eb67d487a979f0bfa26f44db95612c7616742cc89bf0aee60a44dc8505052241749e38e9f22d64ce45af844330fe027c76098131f22575ca2c4ec1937200e421594af24be40f42078ec0a67367d4ab089bd2f3e58ec2ce8599137e26e414885fd20ba4f1c74f916b18ba26dc87a8d731a9624e49df93391a6a60a46d886f9242e33ecb5d8ce717c653c484793a52cb24c1c8618cfb2f3e26f4ab08599278e31745f194f1211e4e94bb189bf22d623849d3963b20ba17f42ce8939277e1be490b89b708566244cbc8d1134f269d4d3b95ef3026459c0eb93931e4e453a861d0c325b6407cb1e941f1abe3584bc388bd116e624ca45954d285e2d2cc098f912bae415a76fc9b51dbe5c04221987f013e502481e82e52f56623c940943c9e4f46ac7935339a67246f287ad79f0bfa5584b1d89b9137a16644df8505052210ac01c906512f6167443490f520ba4f1c74f9237113e224cbea95d332513a7e49c86f9136e07943b88e9f22263e3c850906b33761c848d591b332720a0a76fc9bd136a110cbcf95612c7616742cc89bf12724efc4bd89b90b26163c2bb970126420ab404f8edf3066574407b97170ed2602477b914728664e9c47196752a32564c843948d1d823e3c2828fff0276458c7f4823b00ae3a8c1258ff920ea0ffab8bc9bd136a110c1568edf013e5c042bb89b9085661fcb8b91ef207a0c8ca8782f32fe53a7e3b787711fa24702c3fc09f055a15dc09d987e9f2f33ecbb18d351a9651dccbc931b25b6407cb1e941f1f2e65b2cfac9bb13724e1c4de89bb33ea26d474f89b9007224e4ab08599137e1674b1d88d7277e554c8a099850e2243dc191831d26bd4bf6789989125f967d64dd89b933ea5e7c2fe8939137626f41bf89b900720a4421595610b3226fc2ce963b218e1fec9c893690a0a0ba4bd5927128da41ac801807b214e032c1f197912f6d431e4dd89bd136e4ce48de5791af226934863506b8df241ac39b5391af3e24e4b7895612c7626f42cc89bf0ff61da44dd837f137200e4148842b0b3a235c9df939124221c4479893132ada061cc4a89bb13720ba4bd584852f1d3cc62fe9625330a3cc47af9113293d48462fe893906fe554c90191c11d3e48428dec9b9237a66ea87ada6b137a55842cc89bf13720ba437c8039052210ac2ce963b127217f428293bf2136623c9019559287a238447190f52ea245b2855c9b921565ed2ab0d56129b626e2bdac9b9085600e418b97b4af9b26d438589392f9a527cb508f613111558675289bf2ac2266c38599e712720a444de89b9085600e494594ef2d3a26fc4cd94dd298d) (ReplayFast.packedGroup 6 0x50b28b9d0b92cea57f47a59173137226f4bcd8fbf063a46a29d0d5fd29b626e2ad4c0792b5145ce8b995fd29b626e28b9c99b2bfa59d48b993a111c626e496991c31fe25f327a5d0b910da21bc7a58fb9133657f44de828d2cea45cc9d096b51f1e26e496992490856545c4da8079201664da7a5d5fd29fe3efc4dc596db17a65b285cd5fd2cea42e47a589b8a07326e481c95fd214e60bcb3689bf2dd626f2b36d63b133659b2c17d5fd214e58ec7df5039abfa429cb1d8fbf02ca40e44df96eb137940e6afe828d214e58ec4cd89bd085609fc84491ab063a570401c94fd26fa0e4c81c91c3305e67a2853d5fd214e0a2ca0e89bd242e04c44dc80392f7a10acc9e541da42e04c414589b926025f144de9829283964f64dc8505327a2fd4aba920705ca574cbd58ec512726932a85c131051626e4980950b30525102853c9bd214e4db4b4392932cea416c21f946aa5274a4cbd8936d2d0e429cae989bf11ae64f45fa89b90072648c90b89b905161c44bde5923b2465454bd89305136e26fc46b97af2ac25dcac91d2070a1645fa9b6c9b90a0a5454bd8936d28d64c144db89bf137200e485391352ba6235cbd79561327a2fd4bb99206a8d751ac94997b1137e24e44dc8039214e44d441b88352ba65454c918bf717ea0754a1c993d327e59d443788692a32416c8568fb31fe2110c220858f323e14144da8ec7240e490c77185fd231226dc42782fd2e294db69b69675217e26e29b6d5152f624c144db90a72ba626fc46b97af12ee55844dc803908564db44dc8bf717ea398c1b2924523d63d04c1f536daee655d2853d293051626e490b89392aa61c44bde57b1add626f2949d21702ce0a2cbde89b8aa2b57f4a8a89bca48b26e492282e306ca4a4aa57c9b908563e1ca82802f23d95ebe4df81e503ae451ca0789b6aa2b64f4c9f951513754986a079260a46f1ddca079236a0d30a348345261a11648da977c28d25de49827dbcff123853b6eab08edb2bad4a36217928caa1726e4ab0828d2f8a5ef476d816530523e1ad2cda592a1564de41b85fb2b6a64dc7db53df937e503c9ef59b3b36626fa9e9d8ad27a566cea0799b29d433a84bd7558da88256347c359c5b38a3b6c7aec28d2bae5ef2789d8911e25503ea0795fd1eba52bc4dd89bd06fe26ec213808502b60a3409897b1214e4db49bc802d032152bea578f5d1246235cc73904d14f66344a0795fd137a0a34b1d95071f7e26e2c68d17f31a24d727aec9bd2bfa3d74a0790ed1e5a00b42bc9453137257f4ab0813102b60a34d0894e9085606ec0db819d032e603c7c5807f0196556c0849973211143b687689bd230226e2876c9bd2bfa5584a20940f2a8a3e1c76d85791eba056ca0e90ed0a0a26e2876d0ed08ee426a876d5fd21da4dbca7489b8a8a757f40ad81b929d226e27aecf5d2bfa503c0ad81b929d226e27aecf5d270e26e27aed5d32bfa503caa294af02b6639c14685791eba57f4a07828d137a541ca3d89b89ebb3d74b3a894d137a5a5c49e89b900726844a74850528f610aca8294531fee3e2ca618ebf032a0a0a7aec9bb137a26e4afe9561281e5514a578a7b28f6541476d8ff7285a3d7477689b4a98726d472b87f3298552beafe940f2a2e26e27dfc9bd08563efaa07d5fd137a26e449c98e7051a46042828131281e52bc932940f2bfa24e4c7386f933861be4a0789b9137a460449c95fd0bfa26d47fb95d72f5a654c9d457adabfa0a3401c842b0bfa26d4b6a85052bae53a4ca9874928823e1c72897ad1f5e481c39d95d329025fc2ce1d9c328521c84945963b22fd4996bde99c52f8a5554aeb8fd71f2201e49328ff71f7626d495a96f1238658eca9454af8262141401c842b12720a34a1694af2bae53a4bde87490df2670c2fe9953136a51047c393a92f5a598481e95d322ea46e27fbc1e100f20e4c7fb540fabfa04c44dc8505007226f48c0842b12720a3453d93a71292253446b9a15281e1be489b894d12924e9c4dc89bd230257f449c98e714f61be4a9f8f0f1f223bccaeb94e90e92670cca9958732ba39448d5948e9e1f1be4471893922263f44a148f0f2b6d44dea169137295e5a94aeb94e90e9239dcce190f11f1617ecca981fb2ac6561aa07c8d7129a25249d395fd026226e42828039137a460449c828d14f65ef4ce297c52aaa1c44aeb95871fae01e42fd8ff7338626d43fd940eaa7f54fcb1f5a5b9a6a339cafe929d2cb210ac6a59a5b1f2e0c5ca344eeda58a3bb2ac3d5612882561a9b6d56113764db4a2a82e12881427e84f97c8b1cf57f480489b8ae932d7c4da8c1d34825d24aa698e71fd5542e60e8eaf2a16516aabbd4af2aee4832826d6eb1379530e1468e4f33d201e47dd94c29e273c4c8265561937a55842cc89bf137210accfa897b052200e4832979f062e4d3c8ed962b0ed20bec21f945d34d61414c948e83137a26e4bcf83172ac216644df842b33ea4d3cb1d91db00724e74d30897b0ed2517417d965d274e5ed488896d328c20d5c09a8f2d1fae52c2741c3f907aa3a0c74080caa69f59d4a5851db93720a448ed86f90e225ef28edc9b72f3e55844de91db269e26d4b6294bf30525114c4d534fa3b626dc4dc89bd2f3e0c5c01c829133ea10ac282939d21364d3c93e82fb0aee4c04796847f08f60d5c259534f852226f44dc842b0072)))) (q (q (ReplayFast.packedGroup 6 0x49ccadc4ef3abfa3bccaed91df1eba1be44db893925165a5ccb785fb28513bceafe91df1eba26dcc1a8ef324c2158494590a321ee41ecafe89b72f9e60d4982940f247a48ec9d389b91fa246047c8828d28823ab40949a15249259f4ae0507babfa110c4dc842b064641ea7aec9bd2bfa26dcc1a8131051a26e4c14950b0a0a00e42158f5d0ac25b5403c965d342a4472aedd5db13713ab6afe84431fae3ab472b9072abb757f44de95db2a8a57f44de842b2e160c74756504fa3023ab28efd5fd201226e2bded5fd051a5ef2756d5fd288256a47c356e5abfa167422196e51fae3ab48ef9441209d3956afe8e551cb2077ca955507abfa0a34b1d9506b02b605496295d52c31544e84e8dbf2a2643f4c4892fd2c764c92c1ad7cf02624b42a83cfbf2a0d3f667ec9834a9bb5374afe596db2da3c04c5e542babfa50ac92e5285add64a127a2d6eb1e8953eeb7594fab3535baccd45215add64852d12d6eb3449480eb759202b42b5bacd0a53bfadd64efacf5d6eb33d54b46b7592d0a46f5bac91b5261add64982b19d6eb2c6539e6b758e78acdb5bacb36540fadd6503ab3ed6eb2cf950a6b759429137d3bb6b758eeca1475bac85152fdadd64bf2d2dd6eb34b54c96b759324a03f5bac80f5789add65e22ad3d6eb2b4d5b2eb7596caa9475baca515619add65862a5dd6eb29755a36b75968ca3a75bac8e95143add6450ac0ed6eb303966feb7599beb2b35baccac53dfadd64f7aa69d6eb29a563d6b7598f4a60b5bac982565dadd65972805d6eb20154e5eb759396acaf5bacb2b5539add654e2a83d6eb2a0d586eb75961aa1175bac8455095add64252cb7d6eb32dd4f76b7593dcabab5bacaea506dadd641b291ed6eb2479589eb759626a76f5bac9db5641add6590291dd23b2dd75bac4de531ba6364332bafd75f1365649ec938eb313754a1694289bd217257f414c81312abe4e9cada91112cce41bc288851d349226e4c83848f007210ac7c880790aae156cc09988b019541beaaf90b92b6a44449d3906f2abe42e4ada9111274e04e47c593a31371599e942966703064df2b33d0b9137a57f4c8395fd137a01e4b3389b8ab6b57f4019937daabe485494289bd217257f44dc9a490856641c7c8937d32de444cada555f826257f414c92852abe66a44dc870122fe43dc0ad95c4aabf57f485c89bd33524a14380917f21ee641c03c89b9007204c414c97cf2222557cb51911f136e503c8a3555f937a57f4cd49285137210ac380917f21ee42e48888f8b2abe0b942b0988f2aa666cc49e89b70aee050c75f5907937200e4c1481310532641ccb495c722223e2cba9845f295d5dceafe828d249226e285cd0b92bfa5dcc0f29a62aee75f3cbb989b7281e26f4afe89b908565ebc098856125a2586abb9d1fd2bf9698ed31906d2ee626dabd7d5fd2f5e0a6403f89b9007204c4aad80ca9e8b3d14ba58f12a8fb697c98d58bd9a9662f4a3e59c9ac7609fa84fc8c51196427ab0ed8291cfd60964de947b30494a16afe95171371433669b89bb219a4a12aacd5fd2c7653fabe7c9bb2f9e0dfc4de57cfabfa5f3c4dc59eb8e1667aaaa9c9132aa65564b0e59c5a3026712bdec1672f7957aeaf599c8b3d3395ccf456e38e165b8a7a5d5611e95492692489b29fa33f44afe525da4ba26ca97dd2fb2e915866a079618ab1b5584ac6567dacfa54fa8a8d15113694efe9df89be9cf366a473c528d8b1e4a32cdfd40f337d55561469554a3fb55848fe4f19aac230749918fc11e322f8ad2ccc1d34b1480ea079202aa5754aca8f5203a01666faab0d5612bf95ebeab095fcb42b68544df52d1a5a226fa91bd237137d498693089beacdb59b44df540fa81e26faa9fd53f137d3bb677689bea147428c4df56cbad9626faa51d4a3137d67aecf589beb027604c4df568dad1a26fa8e9d1d3137d450e8a189beb2b365644df54d3a9a626fa88fd11f137d402e80589bea72f4e5c4df5657acae26faa7dd4fb137d54e6a9c89beaa0f541c4df508ba11626fad12c8e1137d59f654689bea7bb25cc4df55d58ef226fa91ec77b137d4ede46b89bea42b238c4df570b937a3f5cb8550f98aba0ba487c92149e973e4431e922b2b1942e6b7589bca49310ac92e4fd181e203cc831539fa73e3a96afe87110df25ef284ad095137d574625d95d124b958ceb1989be9cf326fc46b93de9ceb39d473c80caa5a34b444378ea51fa23e3cafe89bd13724924a8b81e12b5226d4962942c9d4b21bc75290b91e9658ec9db886d150a48f441b95d4a76f4b444de8f4b2c7642e4afe886f10da26dc9db93651fa23e3c92489b8a76f4edc4db81d727b94ede4da95fd136e4edc7d995d52382574c89a89b92a2e6064b3e9a24a5a326f47a5858f0b2658ec85c95fd051a55847528a8510de21b4b3a8fb325a226e421589392f5e57f44de89391f1e20dc2fd91811f0e3d74c5b9429136d5ebe7e897af122e48f490190f7136e5234a7589b51cf626e47d98fd11272245c8c089b70bfa24e4aeb87212e2250bc9594e7b8072490c8f68187030a62341358e7b271948f6a07923ca5a326f4afe9365136e0784ad489b50ff659d49688fbb00f221b44378fb3137210aca16803925de24e477185fd22ce48a291ed08b24793d2eafe89bd10da59d47a593a122e607849b295a9136e26e44de91c323ce) (q (ReplayFast.packedGroup 6 0x5514c0c8085051a5a9ab74d5452ac226f4afe828d03ae0214b749365084e26e487c95051cea6872c0cc9bd2a8a57f40eb828d26ca606472a99570b3a547cd15816902ea54ac9ac89b527c646ac15790892bfa26f4aa293650aee0be49095819b03258eca7e5819b03239fa909d5fd137a55149098f332b4553f6aa295fd137a075c9b289b929fa10ac81d4e7fabfa55144de89b9230239fac0cd5fd137a5514c0c89bb03ae1be44dc8efd08564a34b9183232a1e42242c9988d1f1e53c4cf28b6116be2d2c8a196149f1f26f4a6d9a612bfa5514ab08d732e463e3c4dc8939277e4a3484e91fd19ce51dc6d8828d0df23bf46df8d351376075c78c8c5d27a662b49d28f3732f24c6cd2f92db34f269d4ba597892bf204bcb1e85610aae4b44cb694bb2bd5450e8a19814ae4757f44de9545137246049b29722b0336064aa250dda1ba5512a6dd5611839698667d91a7aa8a57f44de857705f6558414681d723fa469c4dc9a6108560c5ca6d928d269e4444b1d929f2fee543c810836906ce04bc09d95dd2da25b1c9d385612cba3f9294fd29f2a895fdeafe954526ca5fdaa95d5452bfa075c9b2952aaa8b26f4aa28d352f9e26dca079835285a586cb209387137155164dc95fd136e503cc1a942d2c36158421595452c7666a4bcd99c5064651ec76d9992aa8b57f4aa297cf136e503cc1a942d2c365904946842b23be26d42b0828d24764e9cd1292152d6e60748b39305064642242c995d102625fea982d5fd2a8a35cc98297cf136e503cc1a942d2c3659042b0956124764e9cb5b91df136a60749018c5d344a48548b38b4b207230c460e8b5f29e2500c5f192fb343e4c8cb0093a5085636c414699e306fe3f5c09497fb097650accc69a5ab3c757f4ab08c1d23be2d7cd0f93232a8a53c4b009835136a4c144db981d240631749d299e3207230c4a018be3281e50b491d9a25242a459c5a592fb2cb65f3cb0d96410ac24e9cb5b8d73051a3a9421587fb1b624f748c090bf288233ecafb97c925463cdcba5914d25fa352ccc693c321e16716b1d9088b03b57f4ab097cf136e503cc1a942d2c360a3475291df136a1fec9ee8561303a4604ce28f4b2bfa26dca079835285a48ecbe791df136a0a347c7996f2c3218f49154f4b9e9658cc2fb8f872bfa55844db940f306a50b4b0d85612f9e59041468ea5338a48ec9d396b70856477c4da87fb27ba607409497fb0976427c776942b2acd3e1e7eb8f8733d2427c9e5522ba4565442aa2c9b92bfa55142c997cf136e503cc1a942d2c3659042b0950724764e9cb5b928d2a2e10ac8ef89b5051a3bb4ae881312ff55516afe89b7281e60d4a16950724764854d1297cf2a8a545c21591df136a0a348448fbf2ba65414a7f8f9100f23bb43808fd8af1336c4bc4963b203d50b6a169181137150b64db942d20da07947d9963b2b813ece982942d1f6657f44db95d5247a444c146939f13713ece4db923d23be26d49d39a2532de3e3c7c395450ff63ecccdb8faf1ca150b6afe91df285a26dc83681e52ab258ec9f289b50ff6393c1c999e91f7601e491e95d5051a444c2fe89391372536c8e18fb72c1e488c9d586b7236d50b6afe9305136e575491e91df136a1fec727839333d23eec14689b91d4a50b4afe8efd1272444c4da96eb22ce19e486d56ebadd6665c4df5a5faf9e697ca3e986725b6649cad35305abfa40244dc56e5937a05cc0ba96e4a3bf5f3c4de91df260a57f4ab0812b051a26e4c1497c5260200e42828f872882061403c8ea0a60b26e4afe93052c76528c4db8e790df224e4bcd96651f1e20dc2fd9993285257f4215832127795996afe842b260a60d44db940f2cca5904b0d81e5247a59b4b6584ed27795996afe956123be59946188c1d29462f8c7e099bd136e602473c8c5d274a4c0c7e993052c765dbcc9a8cfb1f3643f437c8939251a53746738dbf2ec63974afe842b2c763efcad490891d7659b272ed5fd23be12f472e8e61307604bc6d88d732c7660d414689b7281e5adc2b0855d0aae586c69a81e52baa48f4845966d3392444ca9c82a5056e1234b029657312220846a59324a60b1be48ef9835136e4c144dc96cf136e20dca5189390bf61be4a1489b91f1e39e472a904ead9f5b3c9d39a2524c21584b5b56cf927260d44db940f24765974b6795d5247a15848e084592ddd39e68ef9835136e39e4cd499bf246e4e9c2b0812f097a5fec4dc54a3a3be60d44db94a3260a04bc83499bf246e4e9c2b084bd2ff626e2834d5fd23be26dcc1a94a3260a04bca07815b20d20794cac961b0ac212f4bfd89b8a94757f4b1d99a929463d6ca97979b1371569eb1e95a6a51b57f42ad850125195e6eafe89bd071e0c74bcd51dfa3be66a4b1d89b92bfa26f42219825217656a41c795c0a3bf477c7ae86f91dfa26f4aed91df1eba1be44db89391de620dc2fd94289de7477c4db97cf2bb63d7477986f91272503c84594e12daa26dca079835211658cc7c892610ac25f3c77989b9260a17fc2fe850527755b56b6a88ff28515b56afe91df136e60d47ae89b9230249842b0940f211658cc7c896d50856428cae99a490072575c90394e89dfb3bf477d9a2523815b56afe842b051a01fcb6a802f2b194eeeafe844327765f3c4db940f29c24e9c8c08fd120c63f2486490d9006a09ac7dd91e11f5e) (ReplayFast.packedGroup 4 0x6964757954d28062d2c9cb8c32aebf558486e94db2f9e606490b8be31f8266a45b094f1315a6964757975f28064b44619967d27bd6986afe89bd29b66064d308d732a8a4d942bb909d1b7e2f8c97f8fc13352352c6d881d723fa4c84aa298190e1624e4b7185fd0fee5c44c8b8e652dd240244dc56e9abfa6984be78d7326ca352c6d889b919ce5ba494e97632cb234d4a895321936a2d84990809f055a53c4c56930b2dca339cb7497631a6a3d1411f9754adcb26f4afe95450b3a5b929b2d3652f9e55844de98192a8a57f4b57870b33524a1449c9a491dfa04c40eb828d2c4e503c83699bf2a06411c8d896d1091e12ec81e950b303226f4b3e9772a6cb5514c0c89bd2bfa5abc942870b12726924c5b81d726ca469c15691b51f5e61cc8a89829295d469ec0c95fd2a8a26f4cd489b5234e1fdcbe4917f13721c84b0e56afabfa55144de9819051a59542ce96af02ce26d49bf870b2f925ef4afe874929d226e2bded7bd13715b96b729830a34f469cc0c9215136a402cc7c5009a01257f2c0cc9bd2bfa55149b2857730320aac0a192b30356512ac0cd5fd2a8a26f449c936530321be44dc91812bfa5514aeb92b329d21d24a175819a9b655144de95fd17c64d94c0c903918ba2f44808998b3482515c5af953b3052575ac0cd5fd2ac2))) (q (ReplayFast.packedGroup 3 0x55dc09597cf23a65f1aabbd7cf2aee26f2804d009303267acd3059a9b352402477e53b7a0124edca7d9818ac435884afe5641a76e66a4b205135a26a57f2c7ac70b303166a6cd49818a3a74024d3091d330315236a4695fcac835904c7a9818a12b4254c0c52858fee60629dbd3b734c15f3e14c95fca01340244dc5641b4c25904be75a61b032698494289bd2a8a57f4b2a9a61b4c26924aa295fd137a04c4c5b95552fee26e2d30d5452bfa60642bb870b12726984098975f2dc661cc2fe8faf2e22399438e8fe72ac22d7caa297cf303266a40eb92d1303e5a349ef5561aac24374a6d9819242e2f8c7e094f1315a) (q (ReplayFast.packedGroup 1 0x26f4bc69818a9a726d4a6992852c4a559c33d95fca9a7534cc0c5009a76e4024c7a99a91372574c89a883721ee588492191ed2c8259d4a4689b5250a) (ReplayFast.packedGroup 0 0x20124edcc7a99a91372574c89a88372c824254b3a948d29a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040090000000800000000000000000a0008000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040090000000800000000000000000a0008000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040090000000800000000000000000a0008000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 101, 103, 175, 204, 207, 218, 230, 235] 0x840040090000000800000000000000000a0008000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
