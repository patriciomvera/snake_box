import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a224447889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c470881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5d64234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11d88a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452835) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625449883) (leaf 0x133836))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x1622bc56831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e23c4580f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x16228448889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x104169) (leaf 0xc7d8830e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122814)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcbd9031e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc4581300)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11a804)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc758723e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xced96242)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xcad8e240)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc357f2fc)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd259d338)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x120810)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4d897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec598ab) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11f80e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1942a845)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb6565234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbf57723a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xce595242)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xba56d236)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xca58d240)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d454839) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xc357f23c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc59837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x122894)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x121812)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc4d82302)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10316d) (leaf 0x123896)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c861) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d42a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcb58f240)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc3d802fe)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd2d9e33a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x120890)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11d80a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d893) (leaf 0x118629450))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcd593242)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11f88e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224447889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd42c740cf819e061a1a0ca8d0c922d043234339948a2924554431f953a059418f4333952e23745b188d6865b2a4c4228b5710850a261448a94863f113421e430d91321b1c2b08516860b225c0b84303892e126c180c9c50c3e276c3f289aa85ff2a4c1658b05058d0b2e1658a9285fb2a343ae862905f10bee3d2881a85f32a3426f89c50c910bc65498187057a1efc4254049870e0e3c02483b703090b8606284090261047e46a811f11b50b7e5488a4b0e090b760cd86bb0bca177216bc0c507490b3e54e86bb146e2862162c19b0bca18942ee42c1946e28ec18542bf953a287c5b28a1a857b215c42881868577137442b881e856b2a5c46d82b515360d5422042b986ca0ade2378434856b11cc5288a90855b239415642b385e60bd40b14289851222dc156c8e9030d0aae23784710e150aa657c86e2854f290c51b843c854321e443e817083972a440e78ae503950a3e4248a9285132a54459812d116d0a1e17682e902c50a1616882d703090a0e7ac8f688447088c6c642818446362a13fc2231b1109f61118d8684f7088c6c241bb8376327a13cc1bb193909de0dd8c9a84eb06ec64c426f8376325a0e8c1d1192109960e88c8e84c70744646425983a2322a124c1d11911077e0ef8c72848f077c638424583be31ba121c1df18d909060ef8c6a847f002c631423d83e2304a11dc1f1182108e60f88c0e846f07c46064235811e2fc20f1c1e317c108ce0f18bde83db07b45e9420d83da2f420e4cbc3041a07245da4231841a2ec2117ca370a521b8a116c6890bd6193a111cd810002360a110c7130e2a1c5c38c8187043b21b44388aa88433252c4a6817084272a343278b1d0c9907be5f48beb00bb14ac02e8a9483c314f454b41df98ce066c63441d1990a321c063c0c71535070e63a8add18ed07066508ca301f906ee649819f1929024662a8c5315aa30aa046c08d187d002e0058c4f187e06e400581d703e2313c0488c031826308c00581f1011e313c0488c51186e30e46158c1f1822084c60041b995a2305a048cc3f17f22b1c5fd400b843202440f88c1503ae301c0f78bf703c62f9c0e081bb038607440ef81b900163d9c7b28b768017002c5c241b983722e4a0efc1df173907460e88baa8387070c5dd41bb83762f2a0e0c1e117b102460f881d7011e078c0f68c271852305c6098c03180a2fec5f98be117a608740e481c117662ed45d78ba301222e8210ecbc30b4e2efa10cc1f103ae023c61d8c3d185608446118c13180a084e5f88be915822faa108cc2b1596305a106c20d173e063c5d0420d83822e8a0f8cc09033a302a0ebc08f03de2fd2047c1f1041a075c0e481c1178a2f1c5df8bb3176a2ebc5d1808f174108360f68bd483e3078c5f141ef83de07b40f08bd683df078c5f241ed979a000c5e741e397b606545ee41e18376075c5e441bb838606ec5dc41c383a2070c5d441d183be07445cd41df83be07847b28f6316e907860058b8283bf06e45c841d7837607245db41bb838606ec5d341c383a2070c5cc41d183a2075c7b18f6116e5075e0058b8083a306e45c741c9837607045d241bb838606ec5cb41c3838607247b08f5f16e107260058b7e838706e45c641c183762e540e081c31eba3d6c5b641c380162dea0e0c1b9171106ee0dd81c11ebe3d745b741c180162df20ddcb8b03732a245c3400b950a2de2004c0091636002a0dbc0091632002a0d9c009162e002a0d8c009162a002a0d0c009161e002a003c00915fa002a002c0051572001a0cfc005156e001a0cec005156a001a001c0051566001a000c0011562000a0cdc001155e000a0cac001155a000a0c7c0011556000a0c3ca8b150e2a920c2ca89150a2a8a0b8ca8715162a820b1ca8515122a7a0aec00b14fa00220adca57001505664f5800a829b24e400541498fb6001a09ec7d9000d04ce3eb8006825b1f5400341298fa6001a08fc7cf000d045e3e68006822b1f2c00341138f26002a087c78d0015042630a8006820f184c00341058c22001a07fc60f000d03ce306800681e3182c00340eb8c12001a073c607000d038e302800681b7180c00340d98bb6000a06bc5d7000503562ea800281a7174400140d18aa2001a067c54f000d03362a580068197150400340c98a2a000a05ec513000502e62888002816f143400340b58a16001a058c507000d02962828006813f140c003409d8a02001a04cc4fd000d025e27d8006812b132c0014093898e000a048c4c30005023e26080028103001c25f800480ff001c25e800480fb001c25d800480f7001c25c800480ef001c25b800480eb001c25a800480e3000c259800080df000c258800080db000c257800080d7000c256800080d3000c255800080cf000c254800080cb11f40044063883e0022030c2770009017e11f800080a708e40044051846e0022027c0db0009013606c80048097035c002404981aa0012023c0cf000901160378004808701ac002404180d2001201fc065000900f603180048077017c0024039809a0012017c04b000900b60248004804f011c0024025808a0012011c043000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x1944546430b86162a522bac0010f3915c60d98a5c8943210c54941b7836e12822a9c19d0aa515ae45c8a948acb237454b456191ae2a5a2a8c8df152d153e45a8a948a9b0004125454b916e2a52287c0030a1d06860d0893c8a932134549454790962a4a2a2c8471525150e0cd809a86270c4c54a431186222a522a0c19f0c2d0ebe1d78a9a875b0eb454d43ab87562a6a091c1231519047608e8a8c82330464546412182422a3229fc19b0bb9071e0e38a90839b0734548453d8c9a2a32295c6471519146e3278a8c8a2f19245464515836e29d2166c2cd15250b0e1618a928a27236c54b451191aa2a5a286ca1b1539142e50f8a9c8a13002453c44fb942e2a72252ca21153910de50e8a9c848b286454e4239886e2a720f6c1950a2d06e600484a480e709140398c5d18a6170462a407389f608e461f81b9047230fc27d807303da30c460c8237095a07bc119820d097208c45d68abb175d06e66158c2f037207b2039c073182d141e724841d1c95046e08d8a8c8a0b1aa415643d189be0f42281ccd70d223362280c35f02c513fe4d78b59134d12e625c8bc0847308e462343a187423cb227ec3a11e5513ee11c8c4883df07bc5f644ad895a2ff20d7c1ab15be06ba27bc7b11175013e056804f03590b666fa82d91bed1396693871b1a51134672488eb1c95133e69387211a51055e34d8157030e133600281848997359c1128d64899334d469b8d271a52346c57d8d12898f37d442c8df6898b1c1454844c3952207340e283ad007a110a24fc2bd093e061a260ca2f14522aa225fca3714762a5412f8386897b097c22f83868977239c4718aa8869721ec43f82b7856e2a721a2c337068a0cd21a4c0ef0416081216fca910a760b7a164c40f01ca0f7211fc7f309ae206a11dc6250c5605c2112c2250f0a2a420c0c18102fe058a11ac3490696084629d85aa83e3027c05a881883bf0c744758a9483af0b2454941d18c7218ec0b841c3831e13320ddc6350c5e05c2047c7e5137a208a046cdf505c637da005c1c3097606ec0e881e31906077c11d82350016023c0eb81f118c6314c6328211011a305c62a857717d502365f88c05011a305c62a859d17f502366098c011822309461b808d189508d611a8c1f047e0244619423b847e024411d8c37189a002c63244bb838232b20e1ccc1197e12ec65781c3196112ee0f18c7f04ca09e4123c1c11955078e12384bb047231340f1823b187112ee6308239188e30fc62f8c5515ae314a11cc1e3186a30cc10881ed8392306a0f1c1c9046a30820e4c239097612f40f181ed0972072225ec1ef17dd12ee2568bfe897312e45de84f9177d12e65498bbf006e2ef2003cd73000e35d225bcdaf000a36c225acdbd096a36f414f8dbe896b2a4c3f48dbe89673a0c1e98e84889f3bf44e38efe87430e84794844f1e4d0e861d08a9c89633d240db8f4a847b3d440048f52847708d4612823d095a075c6014235847612c40f78234896312b460044af952e12bc6d18da104e62a6a257ca931b421f146d141c5838a2a42256cbf903c22fea255cdef1c0638146fa8df71bd22c246ef44a9830e129e0ce818489472a7451986b3143d127e3d58822893b27444dc89ac891726bc5ad89a88907155c26984cc8903221c28f851688ff15542ab817088fb1f944de89ac877b3b6c1de8edc88f702dc0c3447991622a52239c2e705ca0612238ca9d142e2d8450f41cf839e2a42236c9a9168a26c221dc43b1539119e4a0894302e111863258a8c819716bc06583eb8b76061a1f0c3e107d62a9a22ecac30359114e54680a9027e0482224c1d3015206ba223c7f50ff605c2222c3570712110e1db83b9030910fe4358875030d10d654a87b11216220c518842e88672a5445b8b531171032e2d780cb0b55011e54d8047009e0eaa217c8b3152910b6225835b088105360ea81848227044c0a68aa888570ee4055838c8853147c2c844278d4e1a8c55444258d4a1aac554430591320c12211c7eb02e110862ad890687433c9c79483a114722a5220fc7230e3a2aa220ec8fb11ea061a1e6c7790799106e22f830a88331c9c554441191b22a5a206c7ed10350b1e1638a928817337467944059a4e0764694440391be2cc446c440191762a5205cc0b901aa05c21fec13b15c604d21fdc34d103903ce0798a8c86e3035c1b843f98bce17720d8cf1103623c4a1fbc1870f5622ea1f6ce191c5d0f8e30f89db0fca0e9a1edce9103423a4a1eacf3307a90f663878a9087af0d6c21b43cd8eba1564536862907261d521e5c5790b020f341e54395872a3cf21eac3951e750c3e1878a9487a724d454b41498fde206a099c133029220621e8c75d0ab2164a1e6cb230b650f26546875d07910f2e2bc85810b610f2631483c7951a192c078864887770eec54640f3820a03cc32340db81b62a321e2c5550a2d0eee08380ff0c8d0ec6228843a87532a74237831e861f0c3c5818310874f26b45b589aa87473b6c1dd8edc87433c9c2308f28873b206c5ab8818873323dc55443959e6e06cc79c40db81b6038c32343938d961b240b8435191260d421c1c57d0b1216c21bfca6714f10dee42a89cb10390de62d58b350b590dde36386c502e10dd63ae85590b210dce30f89b286e3034c3244351912205c21a7ca910e1e2d34383434d90a6215455443438b22)) (q (ReplayFast.packedGroup 6 0x14fc0b845e182e2178429f46db88ce11f236cc187055a1efc47046d58e322aa2368ce411cad1b3e54982bd030e1efc2a446cd8f5a207a052c517014a146a365c23b135113ae2758a928d932ce423046bf9d7a1aae7698ee68d4b077c0c246999e0e105c78446978ba212cc1ca85d3048e0f5413c43b387662a9a34ac717030d1a0e1148aa689d71a0c5aa84ea8d27137434844eb952613ac4ed828e8d232714342c81d169e207a341ca9309d6276c2a246818a4207b2067ca970a76144c08f80cf0b6119fe38b857a811f0af40c387ad011d154654b82ad030e1efc2a8467d8a3a07b233dc4dd103a02dc2304677952217e438a858087ef2a5414482ad0a4e0fda33ac4db0b76165a338c2ad030e1eac2b5466d8b7214c42d8466b88a208e2164c3e9059119a654a87b1148210ba333c4df139e206a332c53703d90ffe1ff83dc837f246426f85290ece16420dec1bd037e04c2331c9d1136a26c20bec17d02f6190a330c9d1136e26c208eca8d023a2b6c091463f857a1c8c31f465f89aa070a26bc4d7038519761ac835702c50dbe4a78a9d06de2a6a32dc0a10cb303042a146578a4a16e42ca46558f4e15d2280c6290ea90d761ae8500897b02bc1fa825f097a2c441c2465184a61532055c0ab0241193e12b854c817f02fc2a1464d86da0dac0b14119951a0fd4057811915ce046a325c13f02860612324c44b0881191e54e8a31127e0912322c56903d9190e15182a502c519064a3894902e118fe1a6871d057918f64a386018f8215d22ecceb51da109f67528e7904f9173e7278e628b9b388c71f45cb9c4638e22e4cdfb1c21171e0038de48b8b373c6f244b59b9e37aa13dc27b0969170e6968d408b5b34b46a345a985ca345a2d3cd011a2d132e6808d1c84df09bc67941c18382333a25bccb5199d12c60e08cc8895f32d466444a98952173c72844a9889e173471d444f889e172c712444f84b2172470942598466132c6fe4233800e12dc6f34007889e08cc12c80071b2d113e2578dd08467113c11985c71ab1113e1e285c51a850f1617385c31a5d0b9e17285ad1a310b9617285a91a050b9613785a719e909be124826f19bd09260e082491995070612081c1196d055e173885f10ca0b9425441558d2e05540ab4195912614740ca86bd0a6e0f121d0c9df0c0107260e485d8841b0724621820d0962316a120c1c90482113c62241b183620e822eac1b10ba917462e885d48c733b6477646379dae3bb2316ced91dd5188e76b8eea8c433ab4761461b9d5a3b0230bce6f050118567238e5c8c27391472e46119c8e396a307ce451cb5183670c8e308c1737c470346099be6381a303cdf31c11181613b8dda8447353411146039a9e088a2fecd251a7117ce6918d388bdf349469d45dd99f63432005c00b19d5176e0058ce88bb3310c12041c98bb2072460e45d9983230c211ecf41047909e679f823c84cb3d047a242479e7e3d12039c07319a508c60398cd0801701cc0058cd483c708c465c40738bb2091c13c826500e6078c64045d9846232f22ebc231197508f67a1823c872b3cd41ca43a19e4a0e822eacf23074113f679084fc8ba73c7c27e41b19df606c22e8cef9036112e677b84b889673bd425c44ad9de212b2140ce81050109fe73f827e87b739f41ed84b31d150f6e1ed8e988b9f38dc2e6ce210b97383c2e4cdf90997378c25bc4af1b9909de6ce827684eb366c13a42639b32098a25acd9504b112be00384b5096e364c2578da4896f12dc6d944b5896a3702111cd610445090e6ae8242846f356c11b427b9aae08ca003c5c704f6001c6aa84cb1ad1001e0038d768b8f34fc2e2cd2b0b8734542d6ccff0b5333c42d3ccdb04df331c124c1c11965090662c820c838312c40e0826f049231e462b82408383070465244b19882113e60c8c2c83df2ebc0f74283975a07ba11ec283047a12c47a7423d847a3d5a141c283089e12c47a6444f847a3d520d8c1b11e1e113c78241b183623c6225cc4b91e1a113c78144b983623c5a256c4ad1e16113c78044ad83623c52140c28109663a3a140c3db1d3909fe13f84b31d1909fe1ed8e9a84fb09f42598e8884fb0f6c74b427784ee09f42578dac84fb12dc6dd4277896a372213ac27504ee12bc6d54277896e36e213ac4b51b8d098e1318275095e36a213ac4b71b6d098e25a8dc484b3096413184af1b4d098e25b8db484b312d46e14223844609642658d7084b3001c6bf42438502090c2658d6e8487001c6be423784fe08dc2658d6c846f001c6bd423384fa08cc2658d6a8467001c6bc4231846209dc0398c7d04c508c60e08ca8841b083413a8259048631ea106c1c1194d07be11b84ad03de08cc10682310971120e11d844702e213bc241409b833603dc05f809a8b3f082c05781ac882b122c4d78415152512fe0cd83590146026a240ca33097d11760ca84808893074c054845d089116760c7848287f3066c1fc424b800209541ab824a86ff066c07a80c101350026004837e8853157c214458b832a0f1216bca9b1496293416b8a90861b0654186422d845a2a322c2c2250f110ae615c8a9c887b164c595859881bb067c1dc80bb027e02ac06e4439953a10f4586843886e30dc4546411f823e2a5a2c1c43d15390e961d28a9a8b031c34548457f8e122a422bdc70b152115e63838a908aef) (q (ReplayFast.packedGroup 6 0x14e433e40ed81d203b40b1429f853e1fa45494863951a137c3b6851690c3069c02081ac90bb2a4468884e510b7346c69847d5951a137c3ea47c7810e190a35fc4b310561afa255c4ab0f8d21660a18124829b074c0a6484f85d611442204439953a11bc0b2843881cf2a443c480e7019d21366938d29099e1cac554484b84a60a2c3a444c99a6e13246888d1a909308343848186877f0efc55347339a4e1ccc6944197832e2a6a423c82b1d7921162078130908714940c343c187822a6a32cc0f70cb11f165258a228f4309740c244c58eee13123c9c75b0a5216423c8c7910ef7000c0c246f7938a26ca016c02d004604da115c22b02611bd65258a9b10262a4232ac351144516be54984c71bfd0ffe1ef83fe87d716e41f544f98b5e2cbc2d943d7953a112c1eb4037806e13e4549427384b60e120cbc7c504e62a4a0c9c19703260e1a313c44d0aed135e2b6862709de135a30dc19f030d185e32086548a9f245448f8aa888032a5451b877a85072a54200854e84ff0a0c3d086f51bde181c1f6860f0c2e186c37b8ebd1d5609fc7358e571c8238ac70b8e0509561e4a34bc2830d2d21063d0861684fb1bd43d0827c895b0a0c25643db8f420f6a2ebc6990bad09ee1da827a800f1a641da81ef000e37aa131c3b504c50f1634c81ef078a351a13ac3b504e918161da860484631a6411841e38d32078a0e0c1ef0d320702039c69900e5113e0f783b50d32113c71c42338d320ed40f782328b8f07bc34c83b50b8d16a634c81ef0b510b9e34c81ef05cd09660f78699076a096470844b183de1a64258483583de1a641e28d4084df1a640f7826e84931a640f7824884831a640f7824081231a640f7809085cb1a640f782e51a39177600585dc8ba30a0c2e841b1850606c22eac2830ba912e614184b889670a0c25946218dea1882419c6f50c3520c63d0827e85031e847388280905f1bd4754482b8dea3aaa414c55f0ac605c23d9c91f0a2909863d982611529204e06185428ef31d6c3bc4811830a110c12e8388901f046c016812081f303d407c8162901b2a6c06281cc90172b4c1024635952a05c440287a5085d040e2ab86350cbd0406080810302c5202635c86b31522087c5698204900f101469a473780f6139c06547338e6e1ccc0c347798ef218cc3aa454b8a9e2d3c2a54805910a221c0b848038812030409841579bea055c6fb48019a4e07ac694429585220a540b147f9953a1b0c52584fa8fd714cc20845c198aa170462947df8aba305a3eec64102e21ea44b947db81f61f6610f82048faf2a3426987d58ece145a3e9c1ef0d320924205826f0a0633123e8c93f14d6129216ac2d305aa2a9a3e7c927120d09ae142826b05991f363d9830700ba10ba388c711152d1f2e10f87c9818a04e23e3cde11526380c70287c385b237a43decdcb1ba51eee6ff8e0105b2372c2e2479d872a174c1ea879c8f731f843f381708f6f271436547b58e2e14bc2bf479b87862a6a2edc9bd1361002e34c85db0f461e6c00547a38e3a32ba37ace9f06de3a8234ccc75016631da141ca9b0d3107be0f784e305050ed61da86f515291e8673a89211ce51e767a3823c8f37078c03946718ce22a523ccc61f151903be077840707b915be2b784ed09ad1e5e2818cb08f2b101c1d247939bc237a23c8c9831302061a3c7c0fb01fa26a2055c13f01551e3620b8409136109c62a6874904e22a4c4ed84a0814b2a340b8823b0bca02923c4c5b1013216aa3c3ca9d14961ba23c2c5bb09b619d459485928cff2a44297867e8f0316f42df8aa88ef72a543d98529085d100659584008ee7061c27480ca8ec716e429785b08ec310241ee475f8eca0d323abc8211046138c4e3811a8b1714d42c54373938a0dca3a9c9a3133a13ea2a4ca8d139e17c41a0454795261d2c06285470a9213e420b81308ea32a3426f89c504760f1a3a6c2570e911d2e54989db09ea1282094c81d0252206a2fac0330826031407c8130845b2a3430f822c8bc305c40dd85f50bc11d26136854c8e8f04f408b84108e8b13a439fc53b06f11b3615e86cd030d013602681848dcf0af4373473d857a061c3d688228dc31b8441145eb85b606122bbc46f088108b654686890bd608b4590857680132924004473b8d12061a39cca97149614ec28847319dce3ba41d18ec51d9d1cbe7678ee288b3335c0a88cd8841b349c3928d288393140c66284ae836f11640db409183920244106472d9ba637a2393ccd70d423362391c5eb045f1d9c11747219db6260c76e471d99ae051c66c44eb9526215c27541a183422aa22f0c2190bc1100e2018a968e371bcc23786e88e272a342f586a10a351c4647485310a251b26364853c8e1f091c13c469b99ae1a6c66c470d99fa3412385c0af034d1a4e42b86928bbf08ec2ef429d92960a72384cd270e5234a2383c0af0719039e2bd80e7098900264eb80088e0b27144d4470388020334217429d8f4a15d20bbc29d052e058a0bac17502ee058a2a2c16702d2058a147ca930a8a2d5414743e3938a0f8a37ece1f1c4d1bde54d8ec70746188c7698ee70d2d1bd66c782611b211bce23b8a9a8de3095c0b143b59b1e1ecc6c843b3876a0eca377c7b112e5177e2ef853e8dd7292c29d82df01ce15ea374c43716d6143236ac7130da91b9e0c3849f0f561b8659088208dbb) (ReplayFast.packedGroup 6 0x16a63ef89750b510b9e3ef897505cd12c63ef84b0906b1f7c4ba883484931f7c12440918fbe0242205c97508150b964ba87df05c917764ba85dc801725d40058cfb1a1d0e564bc839487ab25e41ea49af85de38524cec97519f126664ba8cf6932f0bbc70b466988c6113412244e39232138c2c845a5923219a212cc7f704b112862d085a509411b3e549893109d21b3a4c7c2bd051d1d2e549893109de128234ac7150d29159e0518542871724c43a54259921a29c42b387ce80cb0e1c032838a846725d417787df046617244bd82588f3b25e42ea879c931b1014688498b9a6633f42d3426f92ea1f7c258840b0f4609ba2d6c5ad046d261e4e389a8930719342204981937a24fc4d4497f89ba061a4bec93f0bb52416057890492f7377c4368de092f32a6c79784771e610bbe70582ef1c162a5c43f8e0c85df2a541778e0c8993348426441eb8b2a2c7c2cc41e783d6079c0c24977814602fa4bacced02da33ba403ca911a26347c4034973953a112c175823887af2a7424782eb07ad25c60a681ae8d7f395c35f496f908e3b4a4b6c5c509c3170c13d402b89c200ac546496b8b96173a1c2c25f0709216e67e84051a0a216a4b4c44d0359259e053809a92bf1f7c61f85c10491073e0a681ce8fe3271c4e28a8d0b3e02bc10580e10fe109063ef82408f37341c68d879a92b720346f64479952a246429484788d7f22a435f470787d21c1a4acc7ed0fe605c24abc05d034d1fc6407814c84831704120456f8fe215ba4a8cad30669253e0c2825d0091252611b8d311a890efe6fa83bf1bed012e025818490cb05ac2498864928f0f6c75c4939927213ea189c15f101509ce546820b015e167c407812110c2012c22182730309010e1858043062524ee54a85291275251606184be846f20ac11b427b905609ea121c82b0485180e4158602844720ac1114233905608ca2e3c82b0b8d096641582589287117c057893d870a2c441c3493b952a28dc21749399696129249bca250f0121ae2ad886a926b297c5338780925f00dc2768130925b271c1f4812909be2a32494c91909be1642493ca9d146e21ec28644ab9bde12aa48ec0af0416151402b81a6922f15643ad87548bd3250c2f44913815a0ee41c6470d9a6a1324272870c920b117c0d34903938e254c1b783869203335c3548cd88f37101469843c18f360f022f5cdf51bee02342f548fd80f601fc33848f78e221542421c84315291e46002818687830f043c8484390860a223d7ca9511ca1eba3cac79515351866034806d0c32179c2fd80d891e725241fc48ef802a003c15948ed936e274c4d946bd8d761af40b8443f9bea10fc6fb48eb88262a4a470ca9d112a13ea46fc4630896142a46ec21f01f60b8232bc8b9163a195a38cc7190afd20ae6a982151aa101ce415807311b63332039c07319c9236e66b8cd9198a2bb220bc41715351b762b1865e81b3190436e40c9819203640b8436982c20da440948d9804a235e011812291ab1f04277817084d309a42a6456d832e09b425045698ad215b40b84145828a050455348d38a3e07b2468ca970a222d7c2b048cf93622d0c4d3418183020d842a148cb9dce39047698e571152211a464ccb1096e2a34670871c918f1ddc2ac85b0918b089410f857a8a0329b43bb85590a01230e53681d10eee15643aa439991de0e6228dca8d0d1217b428d4197832e2a5a44ac895152d1ebe3d7828291833bbc4558a9a8b3b01ac2ce44f189e213bc16148bf89e213bc16348bb8f4e199a45cc5250b72165a455c36706d21db244dc9310e7d167611d859c911f349c0f38d2886232a541888ac30625219656682048d9728c441945fd937e1b2a2f7c5fd0bde349c6948d1f1a262bec688485f88c628c421c4833953a09145a684a48c43029c1bf40b5816a02742d944c389862a6a140c2810c41098e1408832846f08dc131423184623392415c07319cd1886415862084ef20ac75f427584ea0ed413b8ddc906309d46ec480d84ea375a401ce6d10611db6043889a88ef2a5c52884771521085610a876d15191f7651887dc8c2f01bc30b47798ab21de23ffc29705d21d323e8c87b111d18765258a910de620322b7c61d0add02ae0558a8c8f6b1f4454e47378f6a2a42375c0770e6d1ade07b88028cb71bac548464586ae1d3214ec7ed053918f6448863c8a431adc29086448c37037c32d4473853222aa081c7f302050efe42f847310ca186a1decedb1dba0ef41df465986d219622a5c54b152900264978008896f175c25b430d8a3e14e418647fd8ffe1ff40b848b7938a04a245ac7b1137a206a459ca4b086d22c626d882091570d9c3a448a99cd620c2167ca9d129a0b3a450c8a11539228e4e284df1035228643d8a37113f1acc3c3489d952e21ec5258512913321ec44c489b8112058a2f4c5e90a7d040e27681028dd31ba454e48998432223a44bc1790aed223e51b87c58d661f121b0c36106c6058a446c7b10ccd2106420883291130924205871c86470c8c54b84d1152920be72983db905e399c1ed488199ae109466c415399ae054c66c473b8b2a2c742cb468d8d1a1cea282ccd719b21c9c28243239c920c8c725487587462a6a438c4c7152521b66fa8b091bed173e2e7827c88471fc4211484581f62112435c92d121a241a3f4ca8d02462af4090467d8d62)))) (q (q (ReplayFast.packedGroup 6 0x10fa33bca910bf21c5433b43d996660f6245ec52511d222f213ccde1152637542e28de91b960b6450441f189b607c42cb4247848e09e252cc2250ec5295e28f842e8cef0f64599867690bb21744f94793923213543c94a4f96aa18ba335c46312ad0ec63358b130761250658982388c0325043004a1f812212ba505cded13bb380c49649c19c66172a256c2f30ed90ade15982b687630bac1d841b19d763b3c77484b30362091c25682788fb303843ec49b789c212d24cec2251015245e3568916933313d43bf889a92db03844d944ad92da12b477183a2932f372c2e2491d99fa34142658a1e8fcf1f0414e47b39c86395a284ca4f0a11171625a8a090f66131c6f085c48f773b8c1ea443986aa113421c479d99fa0b9c270898d10691c3e596856a8b2b01f403a88428abf157c2ca415582aa335a1e0cedb07823b7231cc2771da60e8c77386390f3906063dd876c80df0bcc3a44011802a00440c0401380de019c4ee400d8026003448e45018eba1402310c7e70aae1c3a30cc0710d8a1862301c35902ce188213ac60304e9088e11182748c0b180c302439584461812132c39504c9091e1ca82468c1b265c306498b932e38b2496c9971c5508c6118899c80e701cc4ce42439a96090a47ecce3133122164e08a9c8bc31af42f0486b82c2282a404c9b715291ffe441886a8d131a2454647038e062a52300c8790c010e2e1c58a928f37020447e46af87ce24b22cec0670b39185e03586168d3305b4404436386a603941f4876082f70d8c0bd45e98d5e17a228ec51d0d3116962d28a948e670d5c3ff44d78fce135a14ec8850539170e399898a81931e6c4c54095812a032213dc5c304f51afe72086be898b2a4429d84c494ab113411c46819cae38cc720426784ce153229cc5390d0120d641a827a93df210472b89ee94a71dd43568754807b071401e81cc8e671ccc3cd44e79c6638f21e2c07b09cd08de1e28236904320845ac88188627082c1894a519c5238cc71e4a4d844a26ce105816b0409242e495890a92d314c42a940cb87d626cc065470b889a1c2a0dac20b153a05e42268969153a05e4249808701120d842c181b50472081407482b29493102c26545c38b5210142e149c18d7a249a210ca6b0fde24ac21049af9dc6174e25984ad0ba51ff6486855b0ff9232646489988f6738044d747338e6634c23b4ca5f13821da43d945db87d611fc2cb44fd927e176a1eac1b1095a0e5427e826507aa08f21c7c38f15b60e22521c463089610ba4bbc0df12ed28fe3d58851104128f646282049473067c2f5473389ca344a266ca3904f507766158cb1151a30fc2e0827c82f7037c0bd41db9a4e34a439981dd03b6133251dc2771da528e62da85c2946b13a427c409f813e1642503c21f042a202a436ccb1151a331438e8a068b5f26bc43685ae945b37a45044a21815e0fcc22d8386943f262c2028d30943b0db41b5876c9437252c1bb89bb0431286610c81bb09fd285e6a4824292d302bc4b44a1599c22662509c0e912891b2e54e893f0d9527de4fb827a94170284409427387ea09ca0aac15519b128266ff89ae940f12bc205417382de05cc0b1449f9232127a500caef038d27fe546876d01421fa24fec40b1a0d240e48189aa8b6b102c2d3452f8a5e16d24b6c4fd07a917264b685c885b737d416d8df68ee71dcc4d749b7946226da3f4ca8d041603843f449fb8dd6001442449f79a222a446158c3f13e2170441a85c309ca33f24c5cd07131527b64238f1d13d9262e688885d1a36262a4faca31144527ce6a2823693e330ac61f85c10b5127be4548623108e27b67698ee70f3b12cc3ce42ef8eb60bba355c44d015e0fd41b083868d2f188c42386ab0d2d127e15e849e93d7136c40e49e984162192381c7b114621c0a344c6890bda14f22b4c56902e213bc0e1417b82f625da485c90b0fde241a4f3c1710a4314dc29049e585b2372a4f1c5c50b912786474854a93bf086423849dd86ee162a4eac9310a7616c22a1c0a70a85136626c85bb0879272e47b81708def1f9437b49c98a3e08ea280c6c30a0123de0c784828fd72a3426f89c5078d146e546861f137e146a3d4ca97126223da103c21b040e0812360c3eb087918be54b88e90fd5165636087a8813f027c2ca45e98c5e17ec2f447a98a72234a300c7a90c01270e25c879c8b4b14a42d247db842a1f6a4bcc0890a8924ce0af87da8ba706c427e85d28f7705bc4bc47739bc22a4c6ea8de90f751426499850884b321dc12c47638ec61dca4ddc51f0b1526de3d8842e936b1ebc42146f38de611bc25245b580fe01f41f585b5164a1d8a375cd2703ce34a2273c3eb0dd6139c4d9cb310b691ff63fe892b120d25e605085428cd72a74175866a893f1a1426d849e92eb06740c34889815e0ed2435ca6b0fee21aa415c93104e1171e2e385c8813302642c747178e2e1c5433847df9c5238f2104c20904360812387c4ef0cbd1a66358858a8ba70e541ea870e8953174c1ea43b588c628c41c342ef8a5206fc271811a84fb25d43ef888883df0bbc3ef8975105609f41da81ef0d3212a4731427f85de25e413f47d392ea1f7c3e9469792f21a5a2e4c2ef0b91001e4ba87df1056001a1e2c7df12ea0f12306c2ef0c190fb617783ec83831f7c0e0444f85de1f7c4ba882b089d171e3ef89750b8d) (q (ReplayFast.packedGroup 6 0x18e1e98a951dde22ac0cd876d055e10244f380830a76022c24b80fb00c60c9c0cd876d00f60f4c29d8a9504ae0794188406387d616c42d98225006e0ff446e813103d215fc0318eef058a2a341b1406380c6271c77783ef0416050c085864b03ce067402d8187034a24744d0899100ea025c04e86cf03ee207a031ca8d047623cc29f80b308be095c1a3864e8013254419e8921066e0cec0048eef092e0d8a004ca8d04760f8454684df055e3bbc20489e7138e14ec07d81a9016a031c3768371021e0e7c54684df138e0dc43b580d31dde03ec031812902a208a40938aa7089e06cc00483fa873f04dc01b889b1526191205ac9c70a763bbc07d8409092e1ccc54989310fca0ccc35780b483532a341578eef01f61024462839f025215fc29f82c507f22374059802502be053422f8257077206a440843e18bee177a0d4c05b035104a654684df1dde102406380d31192084c354814b030a06740c381290fca2a4c322439f8f96238c2bf408f857a1f944f5808e8693016c0d24347873e0e22157c24f04d107de130847283cb107419941bd963e207a09ac64b030a235c09a41518282053c109405181060142049c14302a101863f981d10db901467778051053e0a6c549874b132a1882028c88b1dde2a6c43d8a951126225444880931dde21ec44a888b153622441e981bd132a07941a38051092e0d8a028ca951dde105c4ca8985132607943998eef092e01e4034847f020603ec0f2853b11820f743b68a8d01f6197c01b84d50d6e0144060822503ee04dc32c80b304261f5c28b86a107060182049c95112420cec3f983490fe63bbc03c84d51156040c20489e7138e206c13080fb00d211fc29d84730eda030404981031dde1fcc0c78497044a1ddc157859d01a22a32049c3e1006e024c4978051026e08a40fb86590166042c10987d7151a1a8403043e18eda3bbc45587f300d211fc0c784970cbe16740e88a8d01a207dc30d434995261d2c4ca8620855f00dc11286b70ed907963108a92837b06f454d887b152a22540d541bd95261fec3a541ab8c8a180c3b640d18a8a0d22030c063152a0a6c24b834509aa01842d183eb02520cec15783e106220c8419940618b62165c2c983d300ba08544a884f1117e0cf40308039154e079422b81aa819b1b743108037108a2a4a05ac3eb118e16cc01b80cd030e136c05a881c819b0344066857f03d606f43ed48c98272009409841c9839223220e7c1cf15212ac6519850c950f2a4420980c5026200c4543814d03c2072a205cf1b08152abe136824a8e0b18a4382491d88c611442854599887a16642c9805d12420c2a07ac15f01ea029c05f446d937a11b247cca150a062322478c827104903fe08380ff042521a647888f91551113e549840704da0b0a0f7c44f0b9e07bc2688e1e849b09341344049830a096c02445c38b862472433ce5507b519065198641144505263d889bd0291088643488670441083e10a820f0b2107262eb8cc5199a0722386cd05100e34843864aad938e27140904569888e15a2329c4df139e194a555ca9d089a0d5411c4aa595221ddc32d48bd923222f2458c857116120d6689883488532464214470786a6110c383471f8e3e18fa538cdcb14e1238e06381388a5b14b40f6445999ae336422c88e2931b02cc17e4421921e222c210415182a2118231cc3f3036d102e7638639153508de12085d7199a2854257840b123a33f41738237131a16b2551c3e901dd21be25c870e90d31b5443482208b1f246426f858e877302b41dc8388884f21bc2134aa189be118254fca971c66134425543fb8fca0fea54cc61d152d20de0cb8837058507a611281e88f132a7412284a502da1872341c3930489033e3c480ce85b71c9c480818684f3086c341408d941209e416d808d0dd61382084c8e7021105ce0b98a54911b246444643c78ab21d741e386c0951f14ec54849479ca6251c387405181821adc02881368d831d743604a89829a06a24b3c16112cd27be48c84df073922ce54e86c31165279e07d849707b9238e0a581848e5f00c4163410991c60ab426e81088957374c2558def125a181c720860d0c2a27ba387ca9b1d8e0e8c39743f787ee0ab4387466f818e1312150c2a113cd07a6063866f026107960f481e5030905be0b7861a83930724439c7a31429109e4398aa88213109c23040eb81d604242bc4a87806e00d42d541c9896e28540e488fc84231ddc10840f781ee05bc0608542950b137c4e2895910352a0e698824294171c943c881e6934f0dbc4d34793901a282a2f1c5f70bc603622b1c5630f252a0629d857a94ff08542c9447996be11e253ece030c1929ee6158c3f13e2170453c44fd8fca13f2297c55d0a5d29e627084e50f3929de1bb80d705bd29d63ce85a909ca1382481c903134d29ce3d8882492a7254c40d4a719526377c26389e282ab1c24400815494cb17ac0ce843e90871f9424f42838506210a1e2c3c5030d0a5e5498de105b228b2008c08900221db2037c29700dd0a0e3d58282935f1cc44d7439187d202bc22f839093c3138449dc84900061baa132c919127508f6132823c8a2712ec208c51316aa104233bca910eea1ab433b484f82ca213a279c4f30db9149e29389e094c701dc1e248039ca6200a530c21f062529764188dec94b739544014a399472) (ReplayFast.packedGroup 6 0x6fc3b38529166a163a278ca8d09be1522251ca8d12fe128a09dc139157e04ea26bc72712ea1162187ca910bf61dd434a830e890b24fc242441188222a5a251ca8d0c3e1a3436444898a0e000c0db448594660912240c9d113ae1b5223bc29313cd11d654b8a9106ee292c073426b84d60612239ca970c3a1442234c225043e2a3c2d54461856605920e2ca0103890f6e1ed89c11ca9115e54b853311d2292c43d8a4f1139113e54e893f094510e6525843888871fd4300443b953a250421d443990f624fc4fa43fb9232137c4e78a7287ef1eac41243e194da086438243d98ab206fa030c94b043213bc03043c988121f220dec1bd10450396072876084fb1f4c13e8a8c8773244c58083b8878f295454e43b388ee2a6a1d8c4050e122a421d7c5590a4a24642dc84df0eba166a1d6c44d02d6167a118c23119ae01cc0f18cb1195e2bac66c4135826a2a32084c10915190eae1e38a8c85072a5448c8282873f0fdc54a439190ee1ff21c2c6c311850dae370875682cb059431341e586ca07921afc1d10ad10d7603683e0869319ec546408d811a2a4a0b9c17315390d1e43b890a816b1ae405a40938eba024a022c07100890186033806082bb057438f40f786da03da19fc63109e50cf643e8538866f0ec454e43278a4e2a52132c26515290c963bb8916862f01fc2ca4245953a142c5b1824485170a2c557430f95220f642c042cb86be259a164c3d3106d0b1e3948a0a842f28bc3b441f78f0614220f3c439153901be1b5806e83a721f42af41c990fa14820dbc1b71c91071e47c81c88037006c00b84588373008400e8458835703843e5412188c628dc2408a9516220e12026c38d009a04820cfc93f08d9009e16680270585067628c852c82fb134470f85ca828b273451580cc81a3034454a4141833e141a094ca2b126d04963418a9c809704e4464804a82472a4c1658abf059903363b585148013002443d8a95112a3bbc08183510336048c0cd8eef0fca13d454d8353019a1db2091ca930eda095c2398a9a8217276c37b40cd9dde0a8c12b882a816b29b43bc402f805e048a02cca9b075e2b941d5403f86b60b22016ca8d138a137c1e440099126224401f81d11dde00b40048a9110f62a5444a821f00b23bbc14d819b0eda191454d405982e2256406680c5153500fe77780091522224c448803f02e2256402c8a8d0b3a00dc46e8a9a8127085449940599dde002454880fb14c100fe44a887b152a00b401f4045951a08ec4e28128807f066c777829b0eda191454d402d80122a4444988911dde2a4c092802d01f6087c01f8a9b11ba00dc498808314c23bbc24b8a930fca2a3411d89c509be24cc04582150ea21184354804505e1015642b850e808b01fc0d9403f9dde03ec09c8409153500b654981ab112221ec44a888b16c6224c004802d007e2a343ac89c503a2011426f8a8c808b145c2f2856880831aa4230403f8d7229b454881251b963bbc0498a9b043e00fc5488eef01ca0b8401b8a6d152a237c0308218807f00fc49f8a330a16123c1b2857702fa0d8a01fca93098e1f946ef8e5f152a050c77783e9027e0d4c4a78eb1152210240a08cc50e3a08c40e88d13007e11d423480591856042c12081c91a16201c0ce8041152a11d4234819d090a0d8c31c86430222015405a830f008a349a05ace1f198a1c74118800b0be6181430583ed1962078c6668a151d8e0c8c1d1847508d211bc7198f1b0c1e210431180591856090443680c9048620346f68e03125a390472b88a9108e3b4c77389c30e1e3ae41ed8e531c7a389c5048de91ba616b404189f08083051418b830f00aa190c4f3403f86a6102454a83ad007e010418780b509120d8c19281b8833b0cf419b81448083010401d81c6807f011401f81c6816b0cf419b83b280b30fa454a833f00b20c3c18b8145042e02d2049ca9b1dde039420487ca805b224c44880091522049443d8eef005a2a6c2048093152600b454684d706a2179c17e409383a62a44092821f15262a3454d8eef06a62a5422f8409138a07443f2893105fa1d7426f875101f602cc23080930262052c35480371022067417841d3843e03ec09c402d84163bbc0048a9110f62a5422f80af03ee2a6c05783e901ca0314204802d01ba079a092c0c5153503760e980dc805b050c016812483ef07541a441e786a60614221825d07210796247846f109d06de72583230d4906ce1f581870a6216ca0d5ceef07ce0a4c0d28a9a809b203c02641a985aa0b1a0d2c0fb092e22ac3b04009834a3bbc24b800915260a6c0d440d184a60c2a004c893001223340d280830116022477784970356066c00a88d50e7e084411280d083573bbc004889510f62a540cb815083530d8c54d41a59dde225443d8a9500122a344498891034a05c411d862115260a6c54d887b152a22540d541a5832e3bbc0cd8150822f045408b881e82a31f1c04380890eda0d7432741298bca1f52087c8931122178c1a8410b83361adc0b88829006e197a05ac485036d018e1a9849705362a8a028ca9313b6263a004c05106a2066c77787c700a20d4454d887b152a2254004819b00c6020c4cc4063952619143b6400990f62a5444a888b1dde01e402883510336224c10c889106ee2a6c5b1808b010622ac3b680091dde08641bb849700c617dc2ef8a8d06c5))) (q (ReplayFast.packedGroup 6 0x174051811b01ce07444c34143816602bc17e412588c61134092406b8dea150c053806a823b050c011c11d00460ff208ac3e70ec100e61d986f50b0500ae0158a95040607fc4b9820103fe00e45498135022a1b0c1c98a9100021db40538a9a822b045454b41358c76188208ac039152602240158a95040207fc2b981f5027e012c06482870c4207d42b981ff00562a5403c813f0072080c10081f900961db454a864f032e095c0008a6d08be2a4c03081d102e204541c2875503262a443b7877d00ba016c02281c3152624c43f289d11536151c2bb88530269070e27f83631535064e00081d11526018449887e514da0e143aa81eb15221dbc3be84a10b4216ec2df85b913a20bc454d802d06c609a42bb848b048a13043f8413f832a028c02e805a826b130412241158fca1d743ad8a8d00b6167c057804d13520d8c54d40a391261992025c0a30095039e4a6821906a21992064c1ff0c520744546800101461db202dc45f120a26340d3404b951a0bf428080b30095013602d845f138e27144de804d04ba064a061c7330ed9028e051837f153500e601c802b152a08040ff8a9701861db43998a9a80d7031c03540c38146159c37a80c700d6030c54d406b95221b0c262403980562a54546850115222a6c10081ff0e66029c3b6402f89be145a015c039040600bc044802b040207fc0358a9a817f0944133406b928a1182033c5b911d225a2017c02f005600e4548820303fe113454b80bf15221ab43ad8089040608040ff81c9098a031c2b3876d056600041c28238805f02241018039005608040ff844d005e29b43a783c70b062a5c15983b3026900be0ff81f50056113401c80af034e01741d68a910eee020c044820300f208042b9802f0ae6019c54b402f952e14ec03580bf01922a4454b806b153614ec472802f152e1efc4988564805f01ec05787770806047c08a83d301ce1404361802f058e15ea073c973123215aa064c0c9018e159c15982390d862a942bd80e70e520f4c0c38335123619d2064ca910a761ddc26285790e821ca4392818701960fac06441358cde159a064c097087902fe1d98a4b0b0501ae43d887f078d00e601581f50ae607fc03c803880cf21dc261404b817e2a4201cca8d0eba0f64494805d089a069c05982fc80572a6c54e802b151a14045488039040207fc053876d0002040c1e6403980f22a740158a8d0a022a443ae857309b218a4536820103fe07e401c8a9b018a03d43b680010726019c4a68471076607340ea802d138a0ebc0c380050096102420a4067900a05c428f8665152d00e62b981f903fe080403c8a9d00562a342808067011201ac034848315262a343ae84d3087a18a401687f30cbe1b042d085a3000a2a1c54d402b953a29b403c8c2b0482175c039800b0072020c61f85c10382071c68585ef1cbe3c6c10181ff015e00ac6e580c90a0232c40ee8a9b1d8e341c1d184c90c0a04fc0648103026a2a5a09fccc50e3a0bfc1b182e50eda3bbc2e18243101a04fc31d87f30ac618844c0823715263ac43998e1d153d04fe54b8135953a29b443d8a1b0ff103260158dcb00f22a7461582410bae01cc0058039010630fc2e081c1038e342c2f780870112397c101820103fe15cc0fa8a911a26201c30280c9016a040c42d8243101a2a7405a8405185609042eb8c3f0b8207040e3885b026a2a7454b887b09a238cc05a8cfd015e29b478d8001079a0e4c09281dd0c8e118c54d85a71d62069c43085ad00ba374c33284ab07d2203c383413582c6251454d40c980f230ac12085d700e6002c01c8083187e17040e081c71a1617bc0158dcb100e18146898a91015e022472f8203040207fc0fc857303ea3314137871d05fe03243b68243101a070c54b8e33000210142d6845307d23bbc09f8dcb1ba600043ad82a1153a21ec26880af05fe29b478d87410eba1d6c3238a9b1d6209fc70e828706120c1c02d864f08920abc1c4839702690a8654d8ec707460d7a09fc13f10ea01742948ec706bd04fe54e887b000224640578a6d09c624a41a1811d09aa050c09f81250542118c518886115360ed422244539b96374c54e887b09a202bc5368f1b05de2a6c76383a30ec23bbc1af805d02361d043ae8647101e114c758827f1c3a0c2402d894e89572a6c0008eef143209fc4ed8e1d0e662a4a1dac2510309046e271892902350d7e26889191b962a740578a6d1e3624140d38e1d08c612ac0928eb10fe6135445a41c3810630fc2d385a919fa1424658402b80562a5a014c02910b100ae1fa8a9d015e021c044820103fe07d40158463146228dc1da886104b6095402681630a02159c54880c3153500ae54e887b005602bc536820103fe15cc4598a911536204c3b680010fe60492015c3f5153a02bc536820103fe07e42b981f5152e21ec17f876d0002095444488b315222a6c092806900ce18ec062802b03860d7c475892e8057134c015811a824b2a7443d8a6d0726049410c853711a50bfe1bf8a9a80732a742b9888314de130c54b402f91b20bfc01c802e8987243449587ef120d01660cb8058859f2a4406284c285430b3c15040a7814e204a137ccc51856170413740f181e20414371433f82e21ee419f447b96a22072108c1d1135104ce4988210820f041c40c813308f5142e17586488a1301e404581be89e7) (q (ReplayFast.packedGroup 6 0x86010801f09ad01d603a8077087d006603f8081087d005e00b801909ad164e26389dc8b1f21cc12044b58f22116204ecdcb132e12d42304097813a025c40c458191523c7434b4165856605922b3c3550acd04de01b80c70ce604da2bbca490a2d146668985191521121618c87a313f90f3e61f80910b82257c1e784ab0aee1c746578319090915de4fe8484807f0a6c247803e8ae7346c28b45698912173a2b3c2eb0896225a2b2c26104be06f22afc91510a62072148c2910ca102d605a85068a93297423445479ba614e22a1ce3d128d14664fe85188a831be437d8510816b1a7c05a453f84c2153229cc42309a514ce4e889b9135514b62f886528a4f2a5412f844b061514860118d3c829b2a440a68a9889b71f8426d43fd91160ff2266ca911a261014266446993ba1f0c23445199a36145e20289488a2b33f41c6446b88d61194553450f870a265a27fcdd51bc21dcc6f48e2708c2390c30a82631cae39642688e351c790cc61988e5e89e30ed467e870c80572a3417d802a89c7190c1b1417995262a5c54d8365091e138c548846f02f2142c3f38a9489c72a4c54b88910f82137654b89310e710ff648783fc89b71e9c31e44d99232202226bc5eb10e1114e53e84cb08a5134e4ee8469099725ec6f44473829a073c0f0847280bf2a34105805e898b2a544438a5689430a6c20789e689230b9c4f143dd89220d6c1ee402581f61f2c01288dc885725e440542418482285447e88db0509072654b853b09410126215804880831374020409b8392026a261c4e108b216d2260c5f502c50e365248949082a10141c644bf987e170425844b78b6a1e8c20044af81c229821b3c36704da1e5209ec9cf0ddd04162f681050a7904b6096813d103d12ae206880689432a5c49888d089331d9c278438d9a2216d21c4c38d16020e22242ca911a26101423dcd1b150511e64ae8965073902460488a1511fa236c50f446d88da2a52238c31913fa1c74657446d8f62290423c85a4858f17741634223801610342f7880704450b3e1678a9a83830f3c0e044699c0a24b2230ce051315114e702860c8893380c4c5429f90620a7a211c8311bdd106e406829e883320346f742439a66090a20acd3313e508c61188d0a80e701cc684440d80e6342a005c073001509f613e84ca880309f42d3431984fa341a120c241096d0c1e12085d68123024425b4175860e2a72076c0ed02e9070e1e98318823b04745464015802a070a08ac35302290c3e35a830e86eb05ac1ba40a782c2029a1c7c22708d10d76038835c82cb0d540b240df81be0e3a197c939153901b6443832e808b01b4022433d8d620cf21fec7e30f9d0f86449867c858f17bc1634223942e088a163c2c704450f664ed847c879b1fec1e643cf8122175a1e6c4ef0b390ede5488d13080a08e21daca911a22139411c43af90f62a5a1c7c0c1097d083e48c84d5041d0b9e173838e872f1a8c35384ba8133025c04c438f94f220d21c3c88f091109a639389010dcd09461a982a304a209a21c2c2970b5e28221bac16d02be1e1c548436d89c2006c48089fa845709541c34035806a104c115435f952a21ec200433595221dfc2fd82de865f1b1c4dd4329939e1b3218cc53b0ac1015e54a805708350c2620e8a9682eb05d44a28162860f292c1bb84fa85ff091c24c823c83b31c940ec8a9085fb2a344df821285f7246412742f19bc22a4c14f860b13ca203212dc25b03090bbe4a58219129a23da172ca4b15010b1e3868a16856f26f43d3840c855f16fc49285b2839b2a440af81d9039905060a081b6816b02d4724416f86da05ba150c43b15350a7e303860912f637b2142c241095d09fe29d89310b6d057642a885302ba106431f420d841a1c24137c2bd13d61cf2115c0c5045509ae458885709b611ea133cccd142909761aa8896849f137c45b42399a3e34d211bc201153508464e28aa084071fbc2364201953a05ac569833683f32a4c6ef84c7145907d648084d680d733145468cb100d5064e0c9854083bb147c211402f805e2a320eac75b0709072605980a10a2d071e26886fc83870a1c42541ad856e2a720d3c24f04cd064e0a386a11519050e72483191c9502a6549828508261cbc135401d8042007454680a90c961fa2033c52500cd04fe4ac89a88263031c09d41258b7e248c2d8411b806e105c33c81308193121454e40b590d2392a011c0870046022432e8a9a80d71c7411b405f815e203a02dc4df06e9013648c82fa8097273c2f887d480570d240c340238056080c0ff832f004629b41e3402380560cbc54d820303fe2a5c1e38087005608040ff80230c761884549804b02ed008e01180b3015e0bf2011c023152a021c015829f040207fc2b981f5009a008c54a802b06520cbc043829f040207fc0fc81f5016a065422f80c900961db4321805f07c226040218a8d023a1112026c05b00d6117c02e876d0c8606b4000804d072604fc0738210804701e4015829f040215cc0fa814300460bbc2b186b90a5206544e383cf01ce03244d4402380f2050c08d808700560a7c10081ff03f215cc0fa87430eba1d6c54680af00d605dc3b686431526000402f8981026a0494546886112060e3c22289db076e192c011411b810e00ac14f820103fe15cc0fa806b02ee1db43218a93000204d40928393034e) (ReplayFast.packedGroup 6 0x1bac119468b8c3e1d94345821088d327742348021002e1bac4a4468186ea118c0b4458194d6292c18683910d8a1a0225fcc2b187e1602119c5c1046508ae61584be82d305a42a2865d045512f622f84bc8923116451c84908d0729f422982d90f791a0603689de80932184024467d9c4e166a33dc2bd07f5102e268882f081519e634085e28ce70a043ef85688cdf29143c046658926166a0c0ca1d030106ce2ae81b28147147c05143c394760f0a32fc7650975029e04380a68b370e8c2e685b111522a5c71984d10b5e172c41785cf1d7221042cd42639d62098a2a1c5931cbe3ac42b98a971c4e134430887b3108222a4080ceb10746170c763896f1dce38cc2a140a78eda040405343f7857a0fdc0c34659855a0a0a329c45108de0bac4c1465186ee1e1a2dbceb1152e38cc268860f0da238f442088a9105e16da327cebb0aed12e675883a30971192e10c81748c931ec44e789ee8b4f27144f745818b8208ca2bbcec70c6e3b3c77485a7047a21bc2544569905e28ec2ec85d686d3389c2ea42ff905e0bfc1d1418d831a0da228bc2770b0105560aa85170aee1e5c13e43c38c922a6a0a5ca9b1d8e16bc2e588a90502219c17f8a3b1db63b74390814b078615a2040cddf01022a4a324cec7029519164aa89528b7316e40f5464383ca2a6a2ecc3a315350a667588e1f1d8e0a622cdc2770bb217444d745178a2e0552176ca930fca276c27a89310b3613ac3df81b285432a7417582a080af2a5417680568c7f16bc70f85d50bc6389c3688a09002e0502283ce5f0bc50a66719829884c7184413143d59d8e3ac467e85af1c7a21042d88623115225bc77385d30e1e3ae441784c3070f01dc1c34139952e38cc70f858f0ae6389c71e85b115360e8c7638eb1152a33f409c88a90a0e3924725896f00060c7477386eb07a9141e70f858f0ae6389c2d88a9b07463b1c7588cfd027222a4283896f1c6601dc77383d484c7098c40185ac82731ecc45484e70271183624985a08bab38cc2d78e3d0b62178a0aacd111a362a444a4815507190bfe454828104ee28ec2d48ee70baa0bfa2eeca9d1496249a1deca9b1d8e0ef42ee42318462201a2f9c49706c5177e0ca8103043116b67638a9b1d620e8c2ef447b94ba11ea2bdc23b0915132e11d86f689733ae477384898e1e169c25c84a905fd0c565468767042107a624b849b119d078e657824103c610343868a1714ba38cc5468a9d1dde0f8c2d68157198a132a0abce33152e06e4393815709120c5203acddf1c6601d454b40338826180c36f81630af615fc01981e8826f04dc147431593ba0c5203acdd30b2637a42d785ad1082389c3118a090b52005c03a823d0282183218ac60f0be5054e44f8a9c829f335c66c815308b2053c18a4613832a0bba296c5c31d7214b42e88612836328ec0a5c637036104e64b78ee70966184441788411d7209dc76787ba817702ec0a5813884cf099c120463d8ee21e0c55446398b8212da318c0db0afd18b646288e28c531f9434940e381c615fa0f6cec7153638cc2a486d111520a047138e3d03d9189e53489d703ed0566277838e8227056408945438a86174a30dc4c7089111ee2638a7c83db20bc51d83a303d902c6058847a8637372c7198a971bbe10040f784e1003629c40a0896a862b0c5418d8aa687ab12cc54d83a31d8e16bc26183d483db188c0f644c39c3e2a5441788671c92392c19185cb063a130c53845f3908217ca30ac6ff0e021442303ceb115363b1c1d1861480930fd402445ef8e26181a1eac8411d72188c38783d48bd738cc2d645dd8c4617ba2c0c5a90bd50a662d785cb04c6296c2ef42678f46099a0e0c2990e99024604887a30381091e30786d1108216020f6c52d1dce07b412345d78c6e17722dbceb904ee16dc39885a90bad18562e189ec8c273b9c11e81ed896607b22f9c6d10be5183635f84a88c13377c54984c70c15181e02081868c031f0439c45fb9b961c346828a170b1e16bc2d688411c4e188c0fc85a91ba608f42bb84a9003606e425981b7119516566e585948b5b16bc71e88410b5a17ce31188a90bdf16a44b785eb847a3b9c2ea45e3908222a42efc62312de17762d48ee70baf091c2eac4b3095109de13b862c8ba309dc76a45c3908e18b22dbc8471da916c67218e588b5f390430945ad9c823962005c00b0be516ae00585ee8b533c6c2e845a79e361752254cf1b095114b678e85d083db3c74254416180ba07b204dc161013513663b3852c8217187c085404180822a321b3c4d9152904160828a8c802b003c00a412194660482148c2e9052107160e28a9086b30d9c54d427d863209f2053c359014d15262a485928633090418c45a5952a010c04386f08423084454645a386a60fa620483e681cb0fa432180e48b4305ac55541c183822852265c4cb1c4d167e03a8a08816b141c34e80b48ae7372c2b9459b952624c419645959ba607e4713452b9522291c38c447b816e14aa13fc4e90b7609fa0bfc17f01bd11de5488d1109ca11ea1f3c3e708ed163e6e58a931bbe131c3c945739ba607e2170c03709ea0b8213dc27b0709132e1738384890b0c1c666858f096212142b944b58e4e240425a44618892132c23045939bbe2a4c52e85928acf124c2b344d78c66294a1c2cdd51bd20e12040c4c70b8d01de69481d91a4d))))) (q (q (q (ReplayFast.packedGroup 6 0x173c48c808d0a02016c0f981fb07562a4402e800512e1023669e8de11b9630ac1838cfd00e6011c0708caf04821c3450b895b0ba618141788a930842397c2e085cf09a22a3407d8eef1536180c1d18eb101062b4c3b68c3f0e66092470e86830b8615243088ec70cf1011e0118a97011a0bec02340b995262a6c0318eef01061a52023ca930b9e0d1c72f84d1095e344454d80631dde1704615830719fa174c6e58d3d072a180c2098de11d6201cc041808701122b4c3b68c3f02ee1974136873301223874682870d1a36285c71982f112b60fb4234860f0da2210445485ad041602bc226816b075a12b44308047017e0612046ca9715a62a4c615830719fa174c6e58d3d072a01cc65782410e1a285c1788de112b617040418c3f04921a0c13e82fb0b9e0d1c72f84d110f62a3426f89c5009a2a6c301891908263ac404380890eda1974136873305ae38742348611108238cc36888a9011a057c10f81651016085401583430fe6147c2d682191dde02e427d408d9d622a4c2e783471cbe30ac1838cfd0ba6372c1ca8073195e09043868a1705e237844ad85c1187e092434184d104fa2a6c301876d0e663874234861110820e8c5488d110802023471383910a76173c0368a9b1526180c3b687331c3a021c044865d082609b416b855d1856170461f824910f62a3426f89c5009a32bc48c844d02d6170c0378eef04c21284451823f10422a141c0899b06ee1d1c19a835d07d50e462db84b91ddd0bee69e849b14d6020c27f8eef0d2e2a5c54985cf1a7a020c27f8eef1bc2372c615830719fa01cc61f85c101221c3450b895b0ba60e541788d0514d6397c24d8a9b1d62134422282fb095e344468d83911526180c399876c872338741f684690c22210471986d1115216b217dcde118562a4c04185c1187e34f4124830719fa01cc048870d142e2a6c2e784450ba238742a48dcb1ba637a42e9839505e2256c3418caf12be21ec4e284df009a13fc7778a6b1cbe297c533849b0c06246420983a30aba021c044876d0cae05dc32e826d05f6173c48c80830cae2a6c2e88e1d1856170461f8d3d049232bc43d89c509be13fc7778a6b1cbe126c4cf859b02be087c4058391042a218c2dd83430fd602cc0c3805d0cb2001431f42fb85f6228c342802b05b609843b287490b6e0cac71382c3059a143c01b8427099a16743324697951a32c454b8695895e1c7472f8d3d15262a6c30186951c3a1ccc3b646959d622a4c615830719fa174c6e5839500e630fc2e080910e1a285c1788de112b634144af838d0d06374c13e8d110b6a023423085cf09a218444208a9b1c4e1ecc45481008ccb289c328463f88c62a222cdcde118560c1c67e8073187e1704048870d142e152454985d31b960e54178895b0d0609f42e78a9b1d622a44688806d0802256404682331c4e331400b859a8ba32a4c30187330ed911162e7887b1536180c48c844d02d627e42e880af04161c2c430876d0f9a11122e8ca931a7a020c27f8eef0b8230fc5358e5f09362a6c3018c2b195e09242e887330ed9174670e85c39bc230ac1838cfd00e630fc2e080910e1a285c2a48a930ba6372c1ca82f112b61a0c13e8a9b0c06173c48c8eb101121db40b2806f15223444130806d08022a1404682331c4e331400b866489ff37846e58c2b060e33f40398c3f0b8202443868a1712b6174c1ca82f1152629ac52f8a6709362a6c30185cf12323ac41a984a100c626844c486af151a32bc12488a309be1a0c13087a50d0a00ac0498a911a2202b420084e10c7e13fc30187330ed913fe70e84ff152e12e66e58c3f185633f42e08a931536018c657827d1a2210040468e271bc20c1c03980910e1a285c4ad82491ba6118472f85cf07463ac426887b31152170c7198e3d105e3ae42e884b88d270dd454b463f80de1db231dc6030ed918363068a9c8a0f126c53585068b9f2a6c3018a9515261ccc3b645c984ae11120fac1f50999167e77788c1081e0f9a124ccfd195e09046828a8d04fa092421845259126004a218c949100233f41c68949076212d207ac43101ea23bc3b6404f815e082c07083f50052021c044804e892319d40c342cb85961db21a3c55b068d028e2ac863b03a20e4c05140b9951a271426f8919012624cc1a1802b017226944314335887a0cd439d4387832e05421b0c30d0b3e18fa12dcdcb1bc22a4c7248e4b06460c7447d849083df28242878021003207d43ce41b99b9637845498cfd0b9e39247258323063a23ec22c8a39070e07ba00bcdcb1bc22a4c00b801b03721c9c48089fb14ca172200bcc3f1bc229ec00b404d8fda0132015c919151a137c1a1851f0a4a08ec015408d9bc21054396808c843b095c3b6402b951a27143f5802a815b349c69484cf10921cac10e404f841602bc226816b06c21aac430825b015a013c1c445d380e616aa2c0c87b00da192a2bcc493153909ce1398a8c85330cec02b42639c5238f42d8829909a2098a0becec71d6222a44b7817d09710f467638eb11c5238f42d888a912de3b9c2e9870f1d7205f6417817d10cd0e4626f83d114fe0812186c461038f16bc2f185d5038e1b42034c58100d20c3219ac21512ad005e6158016836b2a741d681b503b215e2186ca6b061a0e42119c6c5066901261aa816b089a02bc1058048802f33f44f18021002e) (q (ReplayFast.packedGroup 6 0x185209cce1f1a7a30ac1838cfd00e632bc120870d142e372c2e0801f010630fc12485471536180c54a8a8d02b615cc7138e331c7a16c46ef83a31d62003402a8e5f0ba60e5420d83ed0b5e21044af8ec70c4626646628a4b0a760f3449884c71a2204e400484dd023e1f041bb814302fa192c4f18555033a0b6c17340bf9522344c062821f05c2057c04482cb050e1f1c399825104ae09c40a88139004a065c00480be82e73bbc1808cc5050a01a4399876c829f387c54a8dcb19fa2a446888d1b0862374c2a385eb0b5e389c42089970c4616a411e84a909663b9c4b788a90da239247258323029e077c09685b513c101a67198ec719fa1c3450b8d051c3e2a541d18eb100d210c468d8d110ace17ea034ce331d8e387c54a83a31b963ac42a3807500d2159c68841698c061ccc3b640699c3e01a20a1c19705d6054205ac83d113501562ad83fc801b2a5c615830719fa174c6e58d3d072a01cc2e0801f093602d40418c3f01221c3450b841b095e34446828d1b001a2a6c10580e102ca25246e9842308a603fc77787ff1cbe2a44036871d1d621f9c4cc814318560c1c67e85d31b9634f41ca80730b82007c24d80b5010630fc048870d142e106c38e8d05095e2a444cc8cc509620e346e9842308a6292c00684d110f624c454d80ff1dde1ffc72f8d1101c2082c05783a31d62049c6588a7b0b8a027430888411c661c4476380550c4601dc25f83d08287331470e84b10a8e050c2da8cb109c212fc2e2867c82cb02bc03b83b100a9050e77787e5138a00c411d83a7105a150a093c53b1262169c452889c81ff180c3e385f2816b2a5c54684df001a246400f887b01fe0034268801f18560c1c67e85d31b9634f41ca8073195e09043868a1708362a3448c849b1536180c2e08eb1016a3bbc1f187e50ffe331472f855d01061db432b8c3f0e6609a41248ddf0ae61e746e9895b0c3629c422986111c5221043d988a9020103fe3f2806514ce297c31489c50fce00ac018837b0abe1d9425d8339069a289c141854b06ea017428f81af0476076407f8570816b24c426f8919138a27bc45288af0686024c548853b1139003654b8e1f18560c1c67e85d31b9634f41ca80730b82020c61f80910e1a285c20d83ed1a0a2a6c00f80b50e3a12bc5488999198a08ac1c685470c06126c54a845f001a138c7778dcb1a7a1c7467e838d1ba629ac72f8e1f07463ac476381650baa389c0ad81f8816b007c546812707c633147778a9b0106387c615830719fa174c6e58d3d072a01cc2e08c3f01221c3450b841b07da09242a38a6b1cbe297c5338dd3195e257c24d83a31d623b1c0b285d51c4e265c3ce8cd9120202d430885071c661b42055c0e1041602bc22f8e491c960c8c0a1832101560fcc1f88279085604742e441659dde29ac72f8e1f152a126c3018d3d0746159c6888e3300d2056e399876c824f007c54d87e512622a54301835301f62644093801f151a137c54d80831c3e30ac1838cfd0ba6372c69e839500e6170461f80910e1a285c20d83ed0492151c3f289c50abe29ac72f8a5f14ce0f346578931152a126c1d184c71d6214ec4cc8a4b198a3b1c0ad89310c06283c1758739032e05420adce330b5e2104311815b0c061ccc3b6415b9bbe15cc71381c71c7a00242d88739082205f43e089e30ca21e740ad8880824f2a4410f82e101120b2c07bc2870f8e095c2b6854c8157038410580ab00be1e844a140e5953a03dc1a9848f06c6039415182a505ea05ca06ec5c1049102e631c84e080d316541ea40658fca0854105802b151a1e942d3405b92da0894297405592321f9442182bd155a0dac0a387ab102a061c013c5bb004d00ee2dd8a34804f13a402a401f9536009c00f8a9d0c060234549401f952e2a6c0138a930c06016c5498a9b004e02e405783f504160384014808902460a3400f8a9b004e02e405783f504160384549808902460a3420981650452086c01d8a9b004e2a4c05c820b01c202bc1fa80290092173c044812300ca059410f8d1119fa30ac2e08227187e02446828d1b060e01cc386821b045201a472f8e3309a2018c777828d097a387416c8de11d62140469e82c7142e182c1f6860f1082037416982d10dd625242a486d1115205a42d640dd95362a4c3018413059a09b43b6403b84e61fa422a845b024e06a200fca91018a037410f80a9003e00ec4b84169890e0ef20b2c0231015048e2a281690516118c44a869280cb2a4c536849b01120a34070820b0c060fd405782050412021c3b6805b04521974136825500ca048c51082d481732a5c54d860301720d5c3b640bf88e62a4205cca931536104c01383e71dde173c05c84d10c0630ac1838cfd00e632bc120870d05b23784758852101062b4c3b682c7142e30fc14587330c16170413e8249066238cc70e8a5d08d20fb430886d1108222a42d640b99526180c046c0890eda0acc145405b8eda0cac145403b8076073a023c05d01cd009e54d8603004e2a7430680890565009e0138a968063137c348402780b62a4c210804700622a6c30185cf1232104c0118ad3004e02e426f8cb080b72a4c2e7804700622a6c301891908262a3426f80279526021c044876d02ee197413681d7004e0b8c195853f1041011e0238a9d1536180c30680890565011e54b804701c22a344e284df01fa) (ReplayFast.packedGroup 6 0x123c1ad850b05d62a4407d84a105360f7c1f283450a02081c2358a9a819b033400c8a9a819b2a341f18a93152218640308a9b0c061ccc3b640bd95222a4c4cc8a96815704f4083853c80c32a5444687b1123228c4262895880932a5421a81dd1119011e0018a9d02d6000c54e84931536000c54e8aab05e6180c3b64031985630fc11584b680432a442028d1319fa30ac61f895f080226dc006401f8832134a00cc44d092603d412e40158c061db2006ccfd1412143c010801903e9000e006801f0006011c05783f5015624640248135152e21ec3f3839304162a6c25e801515360a4c2f94015802a00c408c8817056224f42318669098a018200ac4df0eba10a400a4049803e0034001804701560fd405784af041603845488029152e015c4988a9b10f601242c0818f0aae13bc34080b9871e202a055ca95097a2a6a023cad3008d01d639984c080af2a5c49888910c0101563db889302e9013e54a825f0531011e0118a8d003e003400189c50fca2a5c26f804f00ea387c615830719fa01cc65782410e1a34f450b82c70b82003454a801f151a000c4e2804f1536180c54b8055010630fc124829f07da0e8c7638e5f1d6202ac54a825f0676015c301845f0112197402340ab9522344c2028567080213846ea876d0a721ccc6ef81e280eb005448c887b0fce155428f85370686010c39d876b0eca14cc4d585bf0672275c2894047952a0cec1e68a970aba02243b680ab050e000424580d106ee011a027c293153603ec08a40159232137c17780748007007c2e0800d1d6230ac1838cfd00e6126c00180af0e3a0fd45368a6b009e34f404184af1cbe082c0708c3f15220244682870d058e285c54b8e331536266452583a3097a03fc6628a951c3a3bbc11584d103921454763829f07da183c2f186d10b26022441e8123133a226a001c0031536180c1ab876c80072a5c2ae849b003e003400a87e7151a0f3426f891914da2dac54d87e507d2010c24e80bd02e230ac1838cfd00e632bc120870d1a7a285c1638a6714be02e454884051a0a344c68d8949053e057c10f80c5138a26b420b86031c6621ec1f18cc5050a3bbc1d189310b82131c45c80031232297c53384df144e24d421e85970eca229c1a681a08007000c1d9846f0e36035404182f9187e1d9425b84bb09c2100c6ea87bf107603340cb82910ed90336211845303f20b6c70e89dd0102098a001c7e712322a344e287e509be071416783a503c2000c0cb83f70666197c3a840bd90f6297c53385550a3e14dc22e834314061d9428940b98fce21ec54689c5079a292c29d806d06ee10440b884bb06ba1d9408440438c4a03f411d847f00da147c29b845d15220d0c0b68a06802b32bc615801f151a0034536849b14d62a6c1f483e3198a0a1477786030746397c1838cfd00e609043868d3d142e0b1c2e08eb1152a387c22f825f06760ee402b8083187e38cc124829f07da3b1c0218a911a2610142b3821f096e13846ea8423061a07e400a84c080872a5419d83cd0086065c148876c808714ec525893116d613742b08895141a0d44188804306ba077c3bd841c81572a54312835109ba065c148876c80eb27143f288cf0f6e01d414e40a399fa2a446898405017101d63d288f080d330ac06e400d95360034032ca9d06aa180c0b58579078e0bcc3b6403194da04d42ac87e701460e4c24580610a3e039a006c00d004500ae1728a90801b2b4c54b8c2b060e33f42e98dcb1a7a0e5400f802b095e344403980691536082c07081650472285c20d85c1010630fc0488d051a3625246e9842308a603fc77787ff1cbe2a4438e800d1d6213444cc8cc5045616d427085c5013a1844420806514961f94055803080cb32c425f8e290f6622a4080402b95a630ac1838cfd0ba6372c69e839500e632bc120870d142e106c00f8a9b001a01a468280751c3a0fb454b8a8d09be246469e80550fca019401889c50fce0dec429802b0ed61d9419c80ab1522344c2028933043e057c68d89491dde08142a180fd105a26aa055c7e7079a21ec0368a1b0996209c0e44075952e2a3426f891910f61f942d387e7024e00c44e2837b114a22b40158a9110a603343b285670672129421b82ef017a1042034cad3152e387c615830719fa174c6e58d3d072a01cc2e0801f00ea020c61f80910e1a285c20d83ed1a0a2a6c07f8eef095e2a4454a871d001a3ac402a89991cbe3314115838d1ba6151c0558d3d00aa397c7778a9502d201a2055ccb101560b9c30885c51082389c3d988a9020102fe2ca85ea80eb2a5c70f8c2b060e33f42e98dcb1a7a0e540398caf04821c3450b841b07da341454684df152a003454d8603003e0e8c75880551cbe01d424b8493091a121c1818eef1d8e33143f289c5050a38cc0a7821f0bf61ccc2fa808702c501d600f800d00aa397c70f8c2b060e33f42e98dcb1a7a0e540398caf04821c3450b841b07da2a3454a8a9b0c0605cc00f800d00aa397c4988e1f18560c1c67e85d31b9634f41ca8073195e09043868a1708360fb454a8a9b0c0617041a98083081203ec3f28c3f12be092405f801f1536003469e8c2b060e33f40398caf04821c3450b8e1f0ba6372c1ca841b07da020c2e08c3f049203ec02a8e5f12622a5430183a31d623b1c0ad813903ca087c170807501121cfc0048287070e))) (q (ReplayFast.packedGroup 6 0x1bc06a4039803e079c54d401f8066007c0098a8d0aba06fa00fc0130066007c54b8a9b1232037c3b680cb06be01ba00fc01f00660d1c54b401f806600e4249801e8073004c2ae81bf151a018c54d401f9522004c2ae803900a6004c01c80330aba06fc5468a971dde00fc7588d3d017a007a01cc033002615745488a97067a3bbc01f89190a5200e43ad809f15221ab448c85290eee14ec06c8a9b0f4a21e41aa8a4312e6160c38b82aa8073372c6888c2b060e004c54884e5001606fc6588241081a13c43028a8d0e3a331414289fd08ee106c2688eb11a7a21740418dd314f6108c2298997013a2a6c72f8355074625cc7198e1d0da2389c4548038817b2a6c4f4860d01d212b200fcd1118560c1c0098a9109ca002c6e5839509a2397c61f89990b8213cc6f08cb115363b1c120831906aa0e8c20684f108ee21744b9841b12b6374c3418e331c3a007c12340538eb6135a01fc013152e08dc236403380662a542b38a9a8067004c05e8033007e2a5c548877f0d6608cc0158a9b0206177c1a887c50dae1b4c031879905f100fe05e8a9708422a541758033091e0a6c1a28a91017a00fc546850115360a6c20780fb07ba0f94247835b07fe0bac21681c108ca11ac13c880b0eda014c060813a81cf2a3411d804a81bb126454640d983a20c9205ec0bd152900ce0198a9681ab05ec3b640cd830e148c1a1403381aa2a540098033019a2a540658a9a819b2a343b382f901660654066836f15361ccc1bf876c80672a540198567153500ce00980d501fa06540198a9501962a6a019ca8d008a18ac11d83510432004c06a8a910f8a021c54d8001152214ec52586b3006503562498a9505d6112c21d8a9a819b2a3402289c5027d032e39980df0ed9012e0258a8c817b124c19b8a9a807338f401c40138926004a050cd271a52133c106872b0a9d025e2e683da811f139c2d8407b9c6616ba01cc611105e210429640138046004c047803901d212b454d85a08073023c00980470112025c54d8a1d007221ac0d6403980f6287454b8a910a76168417984ad0302031c05089b3044a113401c81b480f72a5c54a89190f6226cc112855d041621944de807b0b422a54156820b05ee12b44da856b014219aa04bc08f04022a6a047c01301c2011c009820b012e004c4d982250112021c2ae820b10ca2a6c02389bd0ca62a5c548808f163e02f40098a9b02de1db439940bd95261f9402d889b09b609fc27780bd0d99025e54a83af06ce0174385408f8026021c54d80890ca62a4454b89b3044a082c4328047137a023c0098a9b02de1db4399408f9526016c44d84db019a023a03dc07b012e032a035ccb1063233f40aa806a8027124c2ae8a9b00262a3402380d50eba00bc06e40d58026372c615830719fa174c0398caf04821c343028047151a273c26f8d3d142e106c06c8a951c3a192448c814907da378472f8a971c66134430780d500262a3402380d9152a2a6c446891909be2a5c017876b139e1ec440c89a506ca26844c988b90c1a0bdc179876d0336256428f859703e210cc217867111ce217c2f68a910a7a07dc08940d59dde020c61f85c1117201a46e98de903da07bc06a861f1989037619b8a9481b32a6c009833681ab32bc54681ef14123314344843e805f2a3426f89cf009a24642c889c912321ec454689cf09be1644017851f0bce2a12013c6a9004d02ae1bb83510339005e61f8caf151a33f46158401002d012667e8caf1a2210045488a8d06da1e72021c0370195004e00980191535004e2498cfd185632bc1208d051a22346c5488047151a012449f8eef00263314142844d1b960c1c2e980730e1a18144e78083187e170428084b71a7a090c20a841b1ba6108c22980ab1522011c54b8043152a2a6c301815a81572a4c2b98649079a1f942308a951c3e0bac54d8e2706aa110454b8e3300ae0ecc210853b126216bc71e83771d8e397c2d888a9050202ac49080d512ca03742c683830b1215f429284f90f6e08ec36d80d91072283c2a040dd951a273c130896501ba0c2c0178a0f00ba162c11d40dd927e2a344e7896512c200bc5118893047503567198e1f1526131c6888a9118560a1415d81bd10a22124261831b036102ae7638e33151a011c54986491c3e131c6888a91195e30ac14289cf19fa09ac106831b09860f0a021ca8d0a0224fc4e784df075e1ec448c8a31009a01b445e8043150a179c05540498092006454d4049951a2a44280848f151a011c0248a930c922a540bc80831522273c07d8a970a7624c406a83cd1536180c06e889306a208ec2f38863005e0814112838281bb2a4c548814309b903560248a93152e24c424780fb06b62a340238649152a142c0bc80831522273c26f839d08f225844aa87ad01aa0854102855d044a0e3c066876281ab0ecc546802f079a18944d183770ca9033627780bd86ee196a024c047151a273c26f893f017a2a34548848f0a0203ec103835b0a160a6c1ff84a107ca0124175834508d62a6a05eca9500c20ebc3d889191462179c3128703015501262108a968027011c0668047151a273c26f848f0106004c04983410bce190c0304013951a0d6c2478a910c3202f45468619139e137c48787ef0ade012433388bb0c8a0ddc18281710a1625944b080130a6a0ecc1a083cb11fe288a05ec0bd00c2) (q (ReplayFast.packedGroup 6 0x27c19689950bdd0366257801280b3016405eca9b151a13cc54a87331536180c3b64059895e004e54b8cc5005a004454e8a910d66177470f80d900222a7454b8a9114961acc10b8059151a01143b384df138a065429d8959017a3bbc00480fb0026054c3a9832f14521f5418a803314ce1b5c48a88c50afe109409840bd953601640088a9d152e2a440418cc5185632bc14286b30bba0c1c133802d1d62397c69e83a31d8e02f206cca9301aa035e54e819500ae00e206ace5f1d6234f46e58c2b060e099c20685ab072a0ed450b841b07da163c03d88410022020c61f822b0b8211c442e85731c4e023c4548a9b0b5a03fc77740bd9c66372c6158307081a16ac1ca83b5142e106c70f83ed15222a7461f85c1032a11c442e8dd30a8e108c1b08de91bc2015c01c40599536004454e8a910d662a5c2ee8a95019500b602c8a9700222a74041802d152e016454d80dd08da1ccc05e80e90ed902f60088a9700b202f454d80dd08da1ccc4a2876c805b2a4c037802c819b0a047138e3d0ad102f654e8a33152217a40a9810306a101660668a9700222a740ca80bd019a004454e8a97032a016205eca9309b612bc01c4059810e02242368a9b08261ccc05e865d0eda0114073837f12b222441be80590c2d033654b8011153a2a4435985dd1c3e34f46e58c2b060e3314133840d0b560e541da8a1708360fb451982450936020c2e0822b187e11c442e854700f614ec525850d112600244488d110bb2397c07380cd00222a7454b8a910d6628cc525850d00222a74449889101ce11b40658a9a819b2a4c2b98a9b1c4e023c76388a90502175c51d809714e203fc3f280e70e3a26f40088a9d042e1acc0258cc51a7a30ac53a8cb109be08ec2af847d0416120451e40bd8e6603b205bca6b0405007e49f84db003d012e07e80e1009500b63f280508023008c008802d00322a6a058c9a30fd500ce54689c50ece0d240194063864e02f200fc1bb07b1004e5468a910e2a14ec2bf89c501b5004654b8063151a271426f80130ece2a4400f802d140a284429d801101e618c2008c013005a007c0318a0f1522147454684f3152a112c175804512b22a5c29d89c509be1d9c5338217140a284406083eb0aba07ac2cc852304ae15940c38221016202dc2bf80b3062a031c07e8010818304b408b840280c7020c0708063153502f654a82650a5224643d5849080c7004c00f8495005a28445028a91141e2a5c060855d00c62c7c05e8a91152e14ec08f89311526032a05ec0bd0cb608944d940bd85d6112c54b83eb017a0894102821502fe08742cc40bd93aa032c54940638026007c24a802d141e28445028a97018202f43c2806315222a5c29d811f12622a4c0654063830e032c03140c195222a5429489190aba19d438b802b044a26ca05ec67f044a26ca04fc5230b710196526865a80a726f401f8a928067137c3b3824f019900b60328a9a803f008c019802d003e004c029806f152d0276270809994e2025a037c19515261f94081838b0f821782029c033003e2a4c0418a970fca0146549893109ea0144275807f036500ce016803300322a6a01fc931057a09bc0de8b1f0f5a1b341f584e90aba16ca019ca9b0026007c549802d00662a5c0bc819501fe00e65468045139500ce00f802d002600cc0318a9680672a5c0298a9b0072007c54984c71bbe34f46e58c2b060e3314133840d0b560e543058013076a285c4ad8a7d1c3e163c03d802d152e00cc75884211cbe21040ca821915223bbc3f28d1109260e8c719805702e21edc0228cb1010600fc38e8a7b10ba29c42b98e290b9a172c04b808f14b609dc1e840639522292c38a86b309262a4c0ca853b0afe23142fb80630c420f3407e89b31519018e02b817080a7007c549849312620f342ab84ef151a0e3c4b640339522292c3f286b3146626f449f898112fa288c33089d706a2035c16f87370a7600ca01cc01f15261f940168013152214a448c8a970fa21f9c4a6803909aa28fc2ed4039802600b444c855d07c100ce29587710a9e09ba016c4931536007c01c8a9700a6004c1eb8a950ac62a4c031835b00662a4415c82f5005a25dc27140638fca0f5c54a8919002614a41ad875b1526018c237834b054e0c5c14482bd093e0264037406380c62a42019c3d7152a074c072803280df2614147406387ae2a540e980130ac603940194053952e004c01c801f15261f9402989db09d618cc4d3806280a7007c7778e3315360d5454b803900a62a44237831e80c725cc5498a9b15560bdc1d48a950a5224643cd8a910cee0c3c0e9839f0f4a0cfa029c01315360d544b98a9518560c1c6628267081a16ac7638e1d09a211b47588a9304b2397c2b183a3098e377c6e581d3006600fc26486050c160fb4123858f08ee11bc18f403f8e3a30ac1838cc504ce27f4041822a8073124c01f8039151a1424009403f952a112c175843b153500e601c80ff153500e6249803908960a8201cce33152e007c5498eef002600e47588d3d098e377c6e58c2b060e2a5470e84d1010630fc2e084f3068e32c472f82410632103426485ab0c0a285c305858f07da16bc36888411152181a01cca9b06aa124c4b9846d152d00ce54684df008a27140268170803f007c5468033002615740df401f952e00cc0098039003e246454d856706be) (ReplayFast.packedGroup 6 0xc1c039870d142e372c6e984230ba60e5420d84531cbe011c54689cf00222a74777893f005e19241f187e51c3e33142a3821f050a01ec54b84db0042126c0f4848b0cc601343c787b715363b1c4eb8625018a046c01f8893006a20ec41f847f0a6e16cc3378510807f15cc713808f11520a047198e3d098617640284021952e004c00b8d3d00a632bc6e58a8d008e00bc3248e1f00222a741f18cc51dde397c7638e3301062a442028cfd185609046828d131a36252418380730e1a285c6e984230ba60e5420d84530a8e01ec02385c10042389c0478e3d11520a042b48e491c960c8c0ef88fb08b20f0425f803e805f2b4c017404d923e0512017c083005d010630180c2805f3b1c71980110026011c0298a971b96005c54884051a7a33f46158caf048234146898d1b1292374c6f08de915263bbc18380730e1a285c21185d3072a106c2298e5f151a30fc4af85c108020034270846100f60104043855d0026005c548805300222a740238a97006e2a6c10f8a93005e085440580f90e65010670f8e27011e38f445482810ad23924725832311f628e41e089e3007f025c0284037927e2a344e784df152a018448c887b14621ec445e85e70c4a04f40838212802f020c0098053151a011c00b8055152e03ec0088a9d09b6292c4e7893f0fca0f341bb803709b62a341e683770fca24fc498853b139e224c1a8823b0bce0d74431803f101601fc2ae8a58806f19440ba875314562894533896312c20be43af81bc804b2a5451884f6802f004c0298055152e004454e8a4b008e2a344e784df002e1864081868b0c3e0d4434480251342030401b80011536180c3b640378efe11fc04283c4804b2a7430c83510c3e24fc26f883302ea289415b87ed06e623b44ec854e802f004c0298d3d195e30ac61f80691b960c1c67e807304821c3450b8011008e2a3454b804d1c3e151c038805515262a6c2038dd31bc237a414d84970846174c1ca841b08a6170454e8a4b1cbe273c26f8cc501f607bc713808f1c6638f404f8009002e268c4d080c1017a344410f8093004a22ac3e5809b0162084402082e9034e061c05d84a6802f2a5c0088a9d185634f40098cfd008e014c6578e5f187e1704034830700e609043868a171b96374c21185d3072a106c2298055092e2a34038804d1c3e151c6628de11bd207bc713808f1c6638f404f800900f622a4140893f1d8e2a6c52584fb0d8a1b1c4ac801715360004301876c802f05d42ce803711ba344400b80b2817b32bc6158c3f00d2372c1838cfd00e609043868a17008e2a340268e1f0a8e01c42e08dd31bc237a40f78e27011e108c2e983950836114c03d88a905023b1c00b80970b9628ec0dc85d90c6e3b9c75d84888137125c04988ab01361db2059c0970b9628ec0dc864e813f01ec7638a9b05fe096c0a540558026014c69e8caf185630fc034830719fa01cc120870d142e372c6e984230ba60e5420d8453152e011c5468011153a3bbc49f804d1c3e151c04f8a930ae60f8c3f284db079a389c662805509363b1c04c40ab944a04a431e89d48133011c047807b1cbe22a4140804d1c3e17046158e331c7a15a47248e4b0646077c47d845907821e7404c8050813f2a6c00980530022011c5468a9700e21ccc301876c809b273c26f8a9d123221ec51887b1009a08fc3284085815605c2038ca9d152a018443d806f94621b143c340538026082c023801100de0384257880b044a089c54b8a9d15222a4c26d889b09de0ddc32d853b15261f9449880530aba19b2037c06f152a2a6c065406f8026011c0088a9715362a74518887b123212bc06f8a9100da1e1c362876d12b2000445a84d506ed018e454828100a328ec2eb849b0a2d01162688e1d1c4e1ecc71988a91c7a0a04205402d9522224453b83508027004454e8a970842004454e8013005a177c54b402d805a2a4c0088a9d152e004c022861315190116022821f01c20c4a022cd3d18560c1c6628267081a0ed450b802d00222a5c54888a11c3e163c6e585ab072a377c54984c70c160fb454e801315360e8c763893f1d622dac72f861301ae32c438e80d5050a125c4fe8eef10ba02fa016cad300222a74009894d152e065410c894b08fe2a6c02280bd0fb2032c016404580222a740098a97032a252c54d836f1522228454a8733008a004454b8a9111422a6c0658a94808b2a344e2823b0faa02cc1bf876c805b2a54294820e80272a5c0168a930fca004c0088a9d010601bc028403395261f940ca838b0f8200e2016c02d151a137c3b38a970026004454e82170d16011430f89c5045a0c543478195020625641a88033122a0ce4060832f09460fac53385230a620e642a787350aa500b654d801100262a5c016806314261ccc3b6406382062a740ca8a950a52246451b887b0c6a01c42f0855d00c500b65488013152e1dfc016405987460da2016c011153a2a443598103046600ac1a886df02a5004e5698cc5185603646578285151a27143b380451a7a372c1838267081a16ac1ca80591526131c6ef860b0fca004c10f8a97005a3ac472f8011153a065449883cd09e600e41a88e1f01ae1f042ba83ed04621e7c50b858f00f6210406d8d130b821d9c6158307198a099c69e8519090a0b6c61f8085013d036e2b98e27011e22a454d85ad1dde03ec1e4855d05c2)))) (q (q (ReplayFast.packedGroup 6 0x1294379878b029a0ce40e683a1000a051402880c7151617fa028c3eb0b0e17b41dd8192809b2a7426d817080972a7402b8174806f00dc546804b152212ba01bca9d152e184c08580511cbe2a7454b86131a7a30ac61f85c10096344c5488ec7153600246628485006e012c548821f079a2a7454b8613032a28cc06489bf0d760d4422387890f1e064434c40379d620e8c2d18eef00a601346578037152a013c3018054806f387c6158c3f0b82024418384ab142e088c14f83ed1a262a440048ddf0b2629742f58157006d015610f807480a7105c3f288ce80a32a5c2108a9c809b2a7407083f503560444086869902420912025ca9500120cec54b8a9b153a292c22785a300962a5c0048a95153a292c12f8a9b00ae1acc0ca861304762384122848b0582271c0d18120809712f4546403f81c2082c215812b13fd00de13d8e268037344c68d8a910a32252401b801b0d36076a01bccfd0b8230fc615815500d1002e69e800a806b32bc27084af1a22009a019c29307de0692008ca931bbe11ea005c4af10b9002600481ff00210026008816b001207f40084009953a00240058a3700222a5c43d8374805f1764031400b81062a5c70f8a9d1a7a00bc54984c71bbe00246158307187e17040ca80351dde108472f8033152e00d47778d3d002200dc0af800a806732bc01980d7007209046628a911a26088c1e784db090a182c2c78eb115363b1c2b983ed00b1002e7588a9d0842397c0178a930012170461f8e1f098e377c6e58c2b060e2a4468884e51332002c6628395012208ac305840d09e211c41f68a1710ba163c2b9807b1c4e210404788a90b5900de008815f1c3e00bc54984c71bbe34f46e58c2b060e30fc2e08035153a002454b8195003e024420685ab072a182c1f68cc5045611c42648a170b1e01ec008816d0192299c26d84211cbe3bbc548885d149614ec2b98e27011e22a414085d9006e012c49f89bd0fca085c26f83cd0476157c0b889ad093a136416e86d5082e051c3164037806229c404b8ec700a100d601a815f002100d60178a9715262a4400480d7153603fa018ca8d0e3a33146588d3d095e27da017c01102d600440af8a91005e00244508a96805f2a540208a9a8013002454b402b985630fc2e08400804f33142e080308043145438e82488013008c0044017953a005c27d4009801200440af8a9100422a4c04189988043011c008816b153a059c004815f1522040c54d823306a20dd45188a9501850026008816b153a057c5488a4b008e05b4004888b153a29ac49f84fa80132a6c04180351526011c010801102d62a745b58a6714be372c69e8c2b060e33f40398cc504ce1c3450b8ddf12b6174c1ca841b098e29f472f815f1a22341468d8a91187e08ac2e084b7082a15cc30d807b005600d4549801102be2a44010816b153a2dac5338a5f008e136c525816d1dde002407d89a3132210241ba8a2501fe2a4c3108a910a761f944de8a8d09be157c013802f02e20fe4069837105fa1d94212834d026d00ae01b871d007e2a4c3f289bd15222a74008816d144a25840de885502ba214c31e802a807f0dd443d88931c3e389c04785d901fe00fc54987e5137a2a7426d823b1d8e127403180a1013900fe6588a7b14e2025c7638062806f372c69e8c2b060e33f40398cc504ce1c3450b80351bbe256c549801102be34446828d1b0b8208ac61f84b7082a15cc30d802102d6174c1ca841b098e29f424d8a91151a32bc0248a711d8e38a404c4035802205ac54e8047006a2a6c0204035952a21ec5188374805f24c426f8555033a00ec1944027951a17b408280e305f9008672f8c2b060e33f42e98dcb1a7a0e540398cc504ce1c3450b841b0022057c6888d051a3605ac54e8a911496011c0b6893f137a10e427d8e1f1122002444983ed004e2a4c2c787e500f600bc615830719fa174c6e58d3d072a01cc66282670e1a285c20d801102da057c548816b153a011c21c8e1f07da009c2c7807b15261f94525893f09f6224c0048891048a28ac4de8e5f1a22341468d8083187e08ac2e084b7082a15cc713808f0042137c265855f1d8e27444eb884d013a004a017c4fd0cc617f476389d701422a3465889490e3a0a142b985b51c4e13840478a71012e004a010cd3d18560c1c67e8073198a099c3868a170b1e00440af8d111a0a346c04185c1045630fc25b84150ae6389c04785d31b960e5420d83ed00f6397c548816b151a32c438e8a7b14e20082013ca9b002205b40af8a9102d62a740238439152a059c0ad4021812e004c07f8ec48027018c2ec401180462a5c009801108422a7200bcb69086d004e54d80171522008424b8013006a15740298a8d0126020c54b8047004e146c17640278026005c54884051a7a33f46158053195e09046828d131a3625246e5830700e61c3450b8a8d008e00bc3248e1f0a8e2a5401a85731c4e023c6e984230ba60e5420d845300f6397c45482810042020c10f80fb05c22a5c76385c1187e10042708a71012e28ec45587e5126202242638011198a0f24013831b1d7615dc30182cb132203da01ac013008e00bc00b8a9100a6008454d8a8d0c922a5439980a6804f137c013402f8022004c023805315262a5c54e8a9b006e0102010c013002e2a442028d3d19fa30ac0298caf048234146898d1b1292) (q (ReplayFast.packedGroup 6 0x33f402680490b260e1403d8e27011e22a4140802100122a6c77785a2804300bc04b8e331c7a15a47248e4b064623ec18e88f5077e116449d85c680372a740038a93152e2a440ca805700710036548800715262a7454b800d008e006c43d806d00de012a00dcd3d185630fc2e08091060e10342788a17000e16ac13a8609152e2a4c5488999001a01340088e1f0b2601ec54e80050936005c6888cfd004e03841058ddf1d8e00245358e5f00362a6c019800880373bbc71983f5015e00a40a089fb0da2138445483850199005e498855d0075003654b88a1153a2a5c0ca86b3000e2a4c070820b149624c454d8009152a12f449f8a33006e0afc44a889106760f3412f823b062205c4006810f0336202c112855d010e09fc3b1829506121efc0e18950800f005c548802100362a7400384f30005008654684ae80372a6c54a8040800f15740418d3d002e30ac1838c3f0b8202442558a17044600946578319000e257c00d829f004200ac70e83ed152e2a74546861f0a0613440028a6b1cbe2dac7638a9b0012168c7198eef0c1e00d4368802f105e38f4713803f0c3e0f6201fc77301ba33f426640358a920f646f0402b95360102012c017152212ba003ca97153a008443d84d11a7a005c6158307187e170404884ab142e088c0028a6b1cbe344c548800905b2126c7638a9b198a00ac5468caf006a38742d18e331dde001c0df8a8c800f33f41248405004e0a7c27083ed1baa183c29c86d111520a042b48e3d1c4e282400389190a0a009201ec8850d7a0aa430e403595360102016c7e50cf500ae00b8a91095d008654a8a9b0081005e54b8a9d002e00844508002804315740418017152e00ac0048a9b153a28c4525887b0dd205b401086c70d8a001424d8999151a1dfc105828d082600fc070800104da08140b8812f09da08d4161402b8106157454e8a9b152e001400b887b1462292c37480210efe1b1436384130a76187c4df8a6714be00241468043024a298c0158a9b008100ae3d7868d030e17e42f682fd095e03ac1a787dd083e13b44e98686804330ac1838017152e228467e8073153a28c4525887b0dd205b4004803d051a397c26882d9000a126c69e8ec7153633141338d05058e1c3450b8021151a32c400e80830416038438e84af005a0a1461f8031040a14546888eef0b8214ec6ea82250aba0a7c2118453005637843b984490c2238cc36888a9050215a452885c700ee200406783d3015100ae43d802a8043157454b8a9d002e21ec5188a4b0dd21b1c362895901062a5c00b84d1008a38744508cfd18560c1c0398d3d198a099c163870d142e2a745188a4b10f61ba436286c71536001424d803d00960bc41f68009051a104c719860f0b3e37842e087af1a0a299c52f8e5f1d8e30fc115804300420b6c2a486d111520a042b48e3d1c4e1dcc1fd879d015a00d2026ccfd18560c1c66282671a0a30fc11580208097110c4e5404595360102021c07d00fe18bc033871105921b94021403d953a29ac0024037953a1acc558402b816a137200bca9b152a0102006c18b03120c2a002c017001a2a4c0028a9d008e28c454b887b0d96191c49f837508862a4410f84af151a26fc0158a9b0012168a015c48b002603f404a851f10160854494400d8106005c615830719fa01cc0028047152e2a7443d86cb076e174c69e8a1704ea2a442028d1309a230fc2e080911a0a346c4a4829f008a32bc01584e11baa108c229804b009a387429c8611006e2a5c00284d11a7a005c615830719fa01cc0238a9d10f61b2c1db8a17152210146898c3f0b8202446828d1b12920114657802b09c2375421185d304ea0a7c229804d1c3a14e4308804b1dde257c5468a31153624fc3798375198a087c062803d039a019c25a8007001a389c3d98051152e108454e40519cbe22a414084e70815013654d80408097005c0028047152e2a7443d86cb152228c449f8497153a21ec54d86f3018a0d6454e887b043e24cc3c480fb031a1db2022c017000a011c54b8a9d10f61b2c54884ae806f2a74004819f006e1f9414b40379dde2a7449f80b71cbe0112016c28d092e0fbc45580ee802f001400b84f31519005e0028a9711422a44257400581060012009c9bf0af500160028a93152a2a6c399863a800b2a5c00289991522004c01b8005153a011c49f810a80272a342574005953a00dc023893f152e24c40028a8d095e082c0708a911496005c54b8037008e002454d8a95153a24fc0028a8d006612bc548804d1cbe387c69e8c2b060e30fc2e08091081a33f43868a17058e3414662822b00420a7c1f680311baa14e403d8a4b1dde0384105801d196238cc7638895005a0894405816d123a004c2578d11185630fc2e0809119fa341469e822b0042375438e8a9500120cec28780070112349c2a2818301a1004e713808f1c7a004c417811d036d00b654b8a91153a24fc498873f09de00b44de848a802f012c00b84ef0aae05b405c404d953a292c49f893111161fdc2ad8627120e1ed43318909122202aa002c037153a011c49f8a97079a26fc00280091536168a002c48b01fa18941a8804b1522057c10f84af1016085402685370aaa1f9454d8a91018a087c0af83cd153a24fc4df848b0c4a0d4407e893113621e3433189d702361f2c46483790b660abc2de81290b0a) (ReplayFast.packedGroup 5 0xddc1ae85e714be299c0068212801f020c29d8931149624fc0008a95075e01b4221800b151a0f3402589bf000a08ec1bb835d0bce297c5338213001b227422b83970aa1002e1d784930a7624c4525801712da016c25786d9044a196c44d84ef06ed001e000816b09262a6c30184ad155500161e684670025000601180830001000e35987150e4500060038a93153a2a5c4988001151a000c43d8005008e082c518844301c212bc1ba8a91101619442ae8158800b2a5c0018001151a228454884ae8007000454680071526001424d8a970416000c4cc8a9102be1f62001cd3d18560c1c61f85c1012210340008cb10632132450b80071c3e257c546800b00d6164c0048ddf0e3a33143ce83851c4e023c2d582750c120fb403d8a9d000a126c54b8ec7153629ac72f88a90502000a005c001152a2a3454d8009097a00240038a971526002c54d8a9d032a168c00f400b9a7a30ac1838c3f0b820244206800119620c642648a17000e387c546800b0b2600246ef8031070a389c04785ab04ea18241f6807b000a2a7454d8a6b1cbe22a4140849b152e3b1c001c5a31dde2a341fa80e11cbe007402f81b7004900060008a9d001a13cc001400d800a2a745358e5f000e2a4c0008a9708860f345b58d3d18560c1c61f85c10122006c11184ab142e182468984d1001a10140af8ddf09363b1c54d8009043e168c2578eef195e257c18c8d1b1292004452e800f19fa12dc2708dd5070a118471986d11152009c6898a3110f62a4c0108cc50c3e0f62013c6110ce500862e08c3f152630ac04087270f6222f4016400f953a28c43b385f10a5200f2000c009001e2a5c54e800715262a5454d84bd00060654301876d000200e2007ce1f1a7a30ac1838c3f0b8202440108223000e12ac50b860907da344c54a8009152e2a74549833b000a29ac72f83cd16d60034202815f1262377c7638a9b043e12bc657895f0632346c4a4859300f60e8c301804f08be097c2d1876d052a3bbc000800f05d2092c1ab80d1049a1694188819708b2009c02e89bf032a1d9c2f88a330d7a02940cc823b05fa072c07881e106120cca013ccfd01460e14713808f00c6025c0408cc50c3e0f62012c4e70ad1008654a8009152e2a740038a9306760f340028b6b12622a6c29d8603009e097c3b6829500ae0ba4125808b06ee0c440cb803b09ba0ccc1a8835d0611003654b8a91153a003400d88a10005006e54b800715262a74518887b079a110c328400d985630fc2e08091060e103427885ab1a7a285c13a80070c12387c1f68a95001a32bc54b8a93152226646628d111bbe2a74002849b1d8e00245358e5f0036))) (q (ReplayFast.packedGroup 3 0x142c0d18389002a0e6c14840038106000c000400b9526001c54b8083001a000454a8003875e06544988a4b0d66015c0ea800b151a0f34177800302e21ea42f282c50e8a1bb4117400d800e2a4c0008a9b0012011c54b8023001e0bac19d800d00222a342ae8087011219340098a0f09ba065c148876d0c05004e02b83cd06ee14ec0008009000a224c0b085268023020c02b80090676000417584930a7624c45258a9b002e05bc4b680e1095e089450e889b0aba021c3b684ef08ea0a54129829106ee222c4a88311032e019418481c2801b020c29d8931149624fc00083af00da110c0058a8d079a012c4df80050476) (q (ReplayFast.packedGroup 2 0x2a4c003800d152e002c004833b00020bac2498a9b02d61144001800f000a020c0ca8a4b0d662a6c0048a6d0ab2140409981d5151a13bc448864109790016001800108a2020c0b5800906760bac24981950a7624c4359893f00ae00442ae8089151a00ec241825f000a0d741888a0f06120ad2007c3550a4e) (ReplayFast.packedGroup 1 0x3c800300022a4454d8004800700240018a9b0b45000e0018a9b0c06000454d80090119001600c81e68007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000200000000000a000000000000020084000000820800008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000200000000000a000000000000020084000000820800008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000200000000000a000000000000020084000000820800008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 47, 53, 59, 86, 91, 101, 157, 159, 205, 230, 235] 0x8400000200000000000a000000000000020084000000820800008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
