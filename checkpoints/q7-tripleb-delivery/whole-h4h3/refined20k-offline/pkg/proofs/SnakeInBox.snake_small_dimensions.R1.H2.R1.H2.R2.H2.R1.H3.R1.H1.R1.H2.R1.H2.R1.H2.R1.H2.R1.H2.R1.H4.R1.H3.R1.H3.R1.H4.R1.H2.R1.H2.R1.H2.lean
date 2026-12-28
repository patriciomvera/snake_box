import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xeddd4254)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1328b4)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13583a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f460881)) (.fork (leaf 0x1422644b889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10d613424)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcd593242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x420740c815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe6dc638a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf15db256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f63ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd85a9248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120890)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe45c124e)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdedb624c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10915f) (leaf 0x105603262)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe9dcc252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10c16d) (leaf 0x11be3026e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b826)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd65a5348)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c63867)) (.fork (leaf 0x108175) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1378be)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x10616f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc5712e0)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722a453889) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcb58f240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe5dc4250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1368bc)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x72064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x106e06262)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a824)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x117195) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4246)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10960b264)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ea1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021c437831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x10de14426)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xce595242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe75c738c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x10116f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd95ab248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xa213c2684b)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xca58d240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x128820)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b736c)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04406)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeadce252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x138840)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf05d9256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x114621440)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf85e925a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1161bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc758e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x10216d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbd5732e4)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x110197) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdb5af24a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe65c5388)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x11218d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x123896)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10760740c)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1101f7)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee5d5254)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x2022043f87d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x108e0a264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1358ba)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c437851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11862926c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf1ddc256)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf83ee)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c1380)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b724c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c244)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea5cd252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11c63126e)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x124818)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11462126a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf7de825a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10914b) (leaf 0x122814)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e003fe)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x13625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x108a0f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12589a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe65c5250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x116e2626c)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123816)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12a8a4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11e635270)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeedd63aa)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f861) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c638a7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x114a27)) (.fork (leaf 0x15e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xced96242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe7dc8250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10416f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd9dac248)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1338b6)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcad8e240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e634c59873)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1288a0)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd259d338)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d638c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd7da8248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x105163) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f73ec)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114e2226a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439833) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5a034)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12689c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1318b2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x10a16d) (leaf 0x11b62f26e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107145) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb024a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613266)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe6dc6250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c678af)) (.fork (leaf 0x11518d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xed5d3254)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12422dac253091516a627f8597126d115622984550c79169607e80ff091d168e47688dd0879168622b84348b3f1aac43388348b3b10d42cdc2d1059e122a22cc9370f2211643ca4445888a188a2ccc92b06a601d4067459792560d4c03c80ce858f0b1c162848a8b2b36dc6e344ef89de303a2c9c4ef181916462778c0a8b0b13bc604456d89de301a252c4a5164515ae2528b208ad3129458f4561894a2c722a3c4a51635135e26b8b148a87135c589453f89ae2c4229ec4d7161d14e626b8b0c89b7136c57b453189b62bd2297c4db15e514b626d8af08a57136c577452989d62a52293c4eb152514962758a908a4713ac547452189ba29ca271c4e314c5147e2718a6089cb139452a44ed89ca294a26cca4509da136451b451d89da28ca28dc9290da1140e4928502896f249425b44b5924a12d2092c92302490236493808c80f7248c03d4057924e015a28cc6b1127113d62f389bb0bc913ce166848a89e315842b1894880a7014c026867d0a9901ae035848a89df300c0008c0489cf191432386490c961244270c75b0eba252226fc07500e1022e28c808b1261136e575849715d9135e5848b0b02731644498813889532be44b98afa894f2c940aa8b26894b2c5c24d8b1881bb2afc06e400b80162b4455f84a7001613a42758ad1094a2a1454a8aa700162b4c5578ab8894f2a644b78a9a894b2afc53d896714f9002e27784a909d62a5c2748a8909ce29e42718a6909c2129c26b84db09be12940058dc51b8627e2005c00b140d12962528a1489bf137c50f44db89b628b226bc4d71479129e2538a4c89c3138452d44a989d613a426e84e309ca2aac5568a9b152a2a145438a7d14ea298c52a84f109b212a451a8a37146228941098a2289e32914520854489df2abc55e44ed89da28842498a2289db12a451244eb9516126454644e989ba139c53b44dd89d213ac26e84d90952291c5248a41146a28dc5188a25041a288a275c4e514ad13a62718a6489cf139c27284e114b1139e2718a6689cb293c0018a5089c7297424a8a5e89c3129c26e8a4a894f135c2538a3a89af136c26b8a2a89b7137c26d8a1c89bf137c2708dc31b8227da270c00b1409137e2528a1289bb129c26c8a38894f135c2538a2889af136c26b8a1a89b7136c26e8dc11b7e27d226ec00b1405136e2528a1089b3129c2548a26894f135c2538a1889af135c26c8dbf1b7a27ca26cc00b1401135e2528a0e8953129c50b84a909ae36ec6dc89ee89af002c4fe44a9894a282a253c4a7095236f46dd89f08953002c4ff44a7941a12964938a088017248c4fd4009801226cc00544a3801226c400544a1801226bc005449f801226b4005449d8012269400540078012262c0054005800a2564003449b800a255c0034499800a25540034003800a254c00340018002254400144978002253c00144958002253400144938002252c0014491925224944a2448f924e248c4a1448d924a24a44a0448b9246249c49f4489801624840044487923e002a242c91d0015120e480800a88ff232c005447b9192002a23ac80f001511ae406800a88c71b9c00344618dca001a22ec6e3000d1166370800688531b7c00344278dba001a212c6db000d108e36c800688431a5c001441f8d2a000a20cc6930005105e348800288231a34005440f8d16002a201c68900150fd62d28006879f168c00343c98b42001a1e1c59f000d0e5e2ce8006871f166c003438d8b32001a1c5c597000d0de62ca800686ef15b400143758ad2000a1b6c531000d0cc62978006860714b400342fd8a56001a158c529000d0ab62938006854f1494003429b8a46001a147c521000d0a2e28f8006851313cc001427389e2000a12fc4ed000509562758002848f13a4003424589ce001a121c4e5000d09062718006847f1384003423d89be001a11dc4dd000d08e626d8006846f1364003422f89ae001a111c4a90005084e2538002841b1294001420b800e128c0024209800e12840024207800e127c0024203800e12740024201800e126c00241f3800e126400241e98006125c00041df8006125400041bb8006124c00041b180061244000419b8006123c00041998006123400041978012122c005415b8012122400541478012121c00541458012121400541438012120c005414188fe002209fc47b001104f623180088277118400441278852002208fc4270011047621280088237108c0044115883e0022089c3790011041e1bb800881f70dd400440f9848e001207bc245000903d6120800481e708fc00240eb847a001206dc2390009032e11b80048193083400040c18416000204fc207000102761018008813708040044099828e001204bc145000902560a18004812705040024089827e0012037c13d000901b609d800480d7047c0004069823a0002033c11b0001019604f800480c7027400240618136001202fc0990009015604b8004809f0254002404b80da0002024c0690009011e0338004808b0194002404180c6001201cc061000900ae02f8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x124c016483984f624d22b7c4970add06ce0d98930836b06d44984205800e0812142c28512690a0e1418934906f20dc49c4831907224e23dbc83b12711c6638c89348e3b1c7449a468991b224f2311c623125d184e4188938886f10dc49e452f838e24ca0e4c1c9126513de34489328903125427b400980121202292c4970c2606842b785891261139649c88a910b22092054c52f01522b7c5708ad715aa2abc4958105157e2b1455984e5153214ec54d40a98a4a2afc484892b155e2acc2728a9901522a6a131ccc70f6e332212ec25d04c6122a2f9cb570be62d62377c8030dd61cda255c4930dde134425549698f761f044a449419282290a292c525159124864908d8e92cf24846c649098a4a2b2a2e0c5c114dd09fe4848a7e809324d401d804904fd1e4649b86ad0fe21e4238dc71b1269257649786490c4d0fde20383f7128d1e6649b8347069624d43568798855f31d41578c7692b3126427f87c50a65255e5d5864d17591ed666387b5199103ae49a827d01d609fa4aac601032a1244002848e92a72fa40f58be692a32ee45dd8bab175a2e7c4c48b968e8b31d43a28c76929f1ef44a446378c6e24c2140c2811269253649580cf12d203324a5c2330761251649a828512ba0a02353c65f0d4e124227ec4fb09fa24dc4958345019d250e3d887ad129117c62f8893c8a03140435fc92b01ae25740694405880a052c1eb46838df219ee25887188a8316bc2d9848c8973246425c41eb8cf624cc0f589310d05149e49981d30eb9070e49981d3038614860d581a9091513ae28b854c89d3163c2ee44dd8816217226dc4930955135e2de85b7091912a649a86ed113e1c82252c92f0c56272431343199262161c323863a862b1afc49840dd8ed61d9c24640bd86320c544a3400b8952250c25284d709c62c1c26d85270a42002c26e84e909d62b9c56a8ae915322abc06e8a9915aa29ac05e892a81bb29cc54380dd15362b5c53e854081bb2a545418a9315522ae406e8acc8a4314845518aaf156d149e557852715722b3c0058ae89287129c59844a996862d044a184a91665250e2718b030a8615ac298c4a7165d138e29889430a4a2b3c27185271575250e572852515922afc5718ad712e22b52292c4e3155e2ada272c4d9153d138e26c8521154913662928943128a138c272894109b125162e08a70928724245404941947e1354520493f97ea001c5fb493b985e0014618492d987a1c2c61f49299a02201c6814927924e24e46b788ab1ad9249e49a8d6d07d235ba490c9391b1621646c4491f9b4e128c6d445299b5e00246d845278a422aa4294890909d22a12290c527123e1704290491f92122a0a2e0ca6b125e29b4348892a894f2c9425389330b822c9a48ecc23046a3082484ca7b011629f2481cc6f1906321463a8c7718d2266c6304901926e0af410a82fa91f3124424c848e91df08a412e820e884724e4213842310611a9e353872091db1924323865e91d71d444a448e78e5e1ce426488cf09221d244a448d78e721ccc21384c90921233e3a388ce913722bc44d889691ab18a449748cf8e9a1242465c8d5112d23264508896918724e423184291069230637688b3913e225a15bc2b70e8a24d2453cd53076e3552449c5e10716091c2484891927220dc4ed8838911f0a9c198854e8f1f1e3c49b46218c4224ba1c5c5dd07161782441c2b90566123a430c67d0b121772279ccc719920c743e1893685930b24279485f90b224e221dc43b1279217611983a690b7054c1f0816c8b63206440d848c82ab05542d88932872f0de41cb85de90b323ac49743dd87b20f744a347038dfa1c0c2464857815602b4245485587120e1c245484787b60f7c4a34843926e1e544ed8796851f1544147854c90671e4449b4825906624e2410cd5310d6355240fc5b90612203e3df87c5092120364e187e090171efc3de87c5092220062fd89488fef24cc0f685c982921a220b7c5c902de25ec0b447e9876225dc1d547db8fee20044a4402f805e24aa3e9c6f109191ee62f289b70bc51ede3dc87b709211e7640f881d09191e3637987188d1b1624346478b96ba2dca3bfc50b0c791dee4dc85568ecb1e6449b475d838624ca3adc69d0e351cc614582ad0aa51cb66bd849f1af91cae4c281c28e531bac3f0431d998e0c74664472589221a9c3cc471f993232ba38bcd0f093a3442372cd950dc91b7e36f89348e0b0df421a46e7933e10f2320c64112611b163628d9e8dcb1b146ce46e390ca218c4a446e18dea1c62342c67d0cf21a143588930835b24c40d6892f0c8e190236fc7290e4a1c6a357c6af12711b762bc84908db717b42f246d993da225a368c73913761cda367c9350e32278c38b46c59b3212846cd46bf8cfa23cc2c786368d6324cc0d081c08d3b1cfc3a089488d370cc424846978e62278c39741c5838a24ca22cc459126d07060e089328d2b0eb44c983ae88cb128423241cb839624ca349c24f0492122a348c0790a0224da2dac2590b691a361ff84010bb91a2e2c585dc8ae7125c2b985af0add1a260e58987038919fe18d8317091d198e33286671291198639989df0e6d197e3a1873d0921193e499846d035205940e046438e0a22dc397460f926a12cc3a1871c8c0b0df42f8c453086916e63d785b88bcf1fa43f1894888b311643ca85b98f66) (ReplayFast.packedGroup 6 0x189203cc93700f2140a4ffc813102a12324fec6a311991a9e353893493f7142c32489cf8c82273c31e469990261a624fcc86710d2124203cc07912551a66352869893ef08541074985845a083a033c06900ce10d20d3c93d08ae10d40d381a5091525f60c4818d0cfd25e61c18381091505a60b4897902d525de0c4818d091d258605b8367067d1c563898715104921660f281d3029207323f8c8591271058e019816310750d661ac87f1126d2556132826709151fbe36388cc86ab1fbc3f58355126d1fbe3f7893492a7335466b831d197632746534941926e1f9c419493f9256035c4b188d8927724ac086892d80ee034a493cd311a8916166918cf70b0924866668ce0923f328c65e491d994632da48dcc7b192124666288c6491ff314463548fd927e24b247ccbb1178d23ae5d88bcc91cf151c5cd48c7970a2e6a405cb85174114e629c8b7290132cdc5a744a7894e2d2236bcb3716911b5635b898519491ade2b6897d192515b629e895318f914f628f893b18cd147e35b851f0a7a15b460c46b7923a314a28fc6b70a3e25dc5ef46b78d0e25845e446878cd625045d9466b8a8e249c5ce45478a8e247c5c345478a7223ac5ba45398a0a151c5af4505894e14e45a544df892a004c16384de894f14ac2538b38805b003c0068493009a1a4c0164071892a02ac03a819f00e10dbe403836e85730ae43a58755056623e2276c5f90326255225fc6870a0911e640484be88ef231c35b445f91fe1b5a20dc91b11f90dce48d86d483ff246433541fd83fe07f2097c1ff025d01760ff805c86e30dcc1b8405b86e6016a135c37304d5087e20d821e8257106c095405988360162048c45f012107de23c81f687db11dc1f6407d88ee01f226cc4d9158a13b44738adc8a571364295880b158d1cb639689209317262c49049f59aa235824f9cd4f1ac127c66a88d5e93df353c6af49e39a5634fa4f0cd2b1a79277e676859293b7331466d49d39986336a4e8ccc519b127366618cd89387326465849bb993632ba4dbcc71190d26d66398c86936731cc64449b18ad23172277cbd309dd26be5ea84ee935b2ea45de49a5974e2ef24d1cba9177d267e5bd8b908ad72df45c9400b80162daa2a1c00b16d113662a184d91541150e54e8ab48a53368429445319b423692054c0a916a514760548b50801702a40058b5489c7147459d40a9933e14c42b585430152138c582499f8a3a2cfa4ccc51d167914a66d185288d8b365c36249219b0e24824b3cd8512cd1cb66b5872c931735a439645c19ace1702494cd650b81164e67f85928b2333f42c8471799f61c5c4948d088e2f1c5c68b4985991e25f663c895398c624ee48e8c4e8ad3307c2b44561983a158229fcc1b0a7d24b660b853c923b15b4496893b182a2474612493b927630ca496c92d188113be5f284ee8a5b2f8c296452397c2148a49fcbdd0a3d15b64bb856d127e2f6c4a98bea927f24fc5fc4977978a25865d789419732249e5c1891f96e223ae5ad8547968e14e62538b348a572b6c27644a791ce129c2a3853915fa2b6429544a7894e2ca2473cac310172a74558427f946209fa2caca2f04fd14a62ca8529123e36b2294c5291b6916562ca880b123e36aa405c5291b651cb63968d79124e35ca396c72d1b0117062e08d77124e35c22e0c72d1afd164e2c989291a19164e38b8d1a8b2316444948d0a8b231c5c68c45858b0a24a468345858e2e34522b4c5690b0a24746164585927630ea2b4c92d189115862b08569123a30aa2b4c93b187115864968c468a7f14fc2b0891d1851158649d8c368a7f24b4622453d8a7a14fc48e8c268a7f24ec61a453d925a310a277c4ef0a7a254c5f9453d927e3002296c5930a5a254c5f8452d927e2ffa291c5910a46254c5f74523927e2ff228fc5850a3e254c5f6451f927e2fea28ec51d0ad202a4580853e8a3b129c59644ed89da158429e852d15fd13b62538b2a84ff148c13f85c10a3e13b428e89408aff15fc497427b99e633c413d8cf106aa33ca13dc7eb126d034632286490c96191c47386c30922132439988cf11d5033e49a892b007a0344067827b12c2220a400c7b10f5a20042dc47c38f86202a2cec93d08a216724b2c93d08ae16724a7ccc7199213cc4a7469980021bec36486988f3324cc0a985268f2b0d143cc435d86a624dc1ae875f0f29252e228894a91df0004477462b892a02140384605892a01d416080708243125c0ac8135024106b60d081ac83eb07ac0fa42d3927a0b4c2d0430f8c0a24f2032c5f903262b5c56a855f12aa04344954063861a264c187404f80c6013c185405580aa019418546298622259418541c792661d744be81c6887f24bc31589bd0c5110e649e843f130e10e221ec43d127910d621a893c920b10fc49e463f8c7e24c231dc63b1261189e313892e8c4b1894497463d8c7a24c231cc63912611a3e003868e85e70bcc49b48cd80021a6224fc49f119920d641a893889471284482447d894611f2069c0d3125514ce24c85328f2f1e5c49b47938f2624da046c08b0119083e000820e92e71e5449b47218e4224d24b8c49702410bd617a893685ef0bdc49b42fb85f624da1bdc49d06f50be617c89368b4f126c2d3496f892a01c2066c0cd1255035e06b892a9213033c49548d981a224aa06ac0d5125509f613e89349077))) (q (ReplayFast.packedGroup 6 0x16422c9c27b19de164a597caf91a4d2cb657c8d28965704dc4b84b29845a0c1a593c15902ba122a350c6a110652c960b2816709152c8e4a88b7f17112a3644c889d1291195e32c86570921256e0e9815302d5035606a895b01a5275e3648a8c92e71e4c4eb8972964331d415c8c768d23134c45f872e84af1a44497425184a2095c2454b1f9266053429349c5926e327c18e89c4963b24cc0af8b1b83ca072258ccd5b1aba20846a18d46962f354c57b8d54962b24cc0f380a50a5d2c4e1aa83470fc10aa615482ab128d2c4626084ad09b52c3e1578c691896315231bc63913aa18da306c60d125d2c36324850b0c752bee29d893e8a871a94412400b950a150c0058aa11689002e28e800a95f334741c28d1e950b2be449c857f15f5299e45e8d7484ff09fc49549ed94ce2a1449a427b925609ec4f68934961714d42888480961324cc05281ed15110136052815100992c1e0a983fd07ad2c164018042960714dc2668822960324ac05681d30062242257fc5f316652bf611983fd074d0b760a88adc851324dc27f87c50f1d09ce14482730a990b6e16e82db12112bde43d887909212bd61a68357128d2bce1af833e95e314d428885568fef24cc05287f695df1cd41c5865e809f013c02a80d695db022c28b830a95d7123426b8ae695d3201c3ff8310943f287c49c4ae78a6e133426d4317844e0c5c3144ae595ae041456a4ae3925e13e44ae4525891a15d426b892f091a16c42924ae1868a0cfa56fc9390af61a8c412479d8a6a14dc2464573891a1e742c68572947728ec498404d809a2b72118c20f045608c445e872e95bb00c441d42398472090c2a74adb86aa0d143f04ad9842608342a64ad38aa608dc2a648f5927224d42488a050d52118c3904689927a23d43444ad188c210a43c94043917a134c26b8a0c805f00bc021883a959f0ffc1eb4acd830a06041d74503925e191c28148ab915624e2461c9390992133c248848d0aea230a565c8bd09a61cba115c22b041d2b2644f8938958f24e410b8215104a227c49a4ac5806a20ea03fc08500e101ce03f8072958715742ad894894ff2ad453f4ac19266074c0a981c494bb24d432f8a5d09212af61d383af044e025c24744f58bd6160c27a4abb992a296e6568cbf14b5299649a865f09221aa4390430392660794532429b85360c0c2a74ab98bd612422f6c5ed0bc12ade12b825103392ad6156828b0a9d19465d5865117592ace497864909fe189a21fc92f0cca191421f49c5994e32ec6684627925e18944e286268eff24c432f88ed0efd2ac6288863689b32abc26c447f88fe2522556c55f11b12aae03b8976955300fc484459589f2189213fc595007e09fa553cc5518d10116069890900aa01142474aa59aa621ec6aa4aa381a601144844aa196ae06445ac4329998e0ca46644a458e8629124c8c3ab13220eba54fcd351a8d2a765ab860116b12a5e5c08b88952b07b40e245718a8215c24c9c9930759194e5d586531759203e663880f19912a4e285854e879324c42c186410792177a548c76505fa20ca547c22d074d2a3635088cc84b7098412d848a833b06740cf848a83c7078c0e249dd8e66277439a4a8b89921cca544c93303a605240e24a8796ae17e45ac4a8598221abc60949ed99e20d6467941d79756195c5d641d183ae07444a345718ae215ba344c9ed0d112a0e2c788b909d208e42f24a5b93b6254c4ef8ce913c2164452d4a6d8c8a29b2540c8070e66134a53fc88f12e529f62bd88690c2528764988647143912a649a86ad0951121e2078487129129ee348890894f32b5c56a810d0222123a53bc22d0fd129d61e188d494e707bc204800894e316c44604a6f89261482536c64b129129ae65f8cd480e701cc4b74a69840607cc11d889294cf304410d8c1294cb057c0e04a63847a08bc2a746b183ce1ac2530c65f09221b0439c4a5f8c92189252ec6a90e39296e4f78d2914aa296669c8a579a96356a52ac98b12521b144b385310dca14a23fbc7f71265294e11d82450a9d1fde0e987f694a306844988a331382288a527c6c70d4620644664a4d8c921242525c1ef128d2926130825b0a41291e5c48b9e948b29044ee84cb117a1cd2521c71b13ae1c72520c4cb117a1cca51fc9350cbe124435484a8947b13fc3cd4a3b8c92143c31e4a39900a145c269854c946f20941e187b692f724cc0e0897b0a5d28d625784da946724c42c186470c7d28c649a889f145f1ab4392c71904821c8222cc93708b216e427f8724945b24e444f881113f5288e0d08a23126128ae49b86ad11d220ca514c5130901289e2df8526944b24cc0e881e109ed288e2c181ac944324dc27f89408563188c15888d493f724e44fc8a048f2327ec4984519926e23a43c8421b8a32086c49b4975926a0f8401e827c836b06cc4ba81b4943f15ec43d8612943b161c31f4a1b8116020c2a64a19811603842a6440188020ff43974a178d56184a50ac8bf09d1053e0a7848a810f022c043854c94271a7c35d88cc94230d9c053833e941f0a3c2a8824513f128363978733084a224a1b6c33106da1a3a411c4b109b50e16411893d0709282e49b84fb11d22502504c29b0606154a4a0c9370d5a2502503c4910cbe1b0c39c4a0592721edc41886a9140715ec248445d906211744124a018fca1fb437145038af6) (q (ReplayFast.packedGroup 6 0x2a45b2498396ae2d644c18b4497f3323464582c30eda24da4f4c61313d2209250bc93911d2192432389f9142e12425f4c55f0aca124207cc4cf091903d607c80f505f12f2637b8a3489bf24ac1a9803d1299028605084de93b324e441a89d910611846308892e8757063c0c58946826f004c007897908a604dc1d54b91997e352c66a8bf116d52e16599880916c22d8c5508b450dad21464288d42970724cc05781d30e552d9e0f584d30bc11cae499872b03891ac63588932965f135c2ee4b2d89a613a2586c1eb03ca18f2581ccd119a61ed4659891c935b0b0c3b4893689d319f427449a398fe0abc59f496d92661d744b681c8894723842514989935a268c5d58bad17462e5c4c48b9493c711b442a843493c3068458a4555848a08ec2aa49999332278a2c9c59313c514fe2c989e08a47148c29f451d8a3a2d924f6c0a916cd278e59689e28e2f2cb469d45698e2e333467345618ac227b42b48c5e9593158462d494f8ac2316238bc717165d16466758590817702e405d45ff863a24dc40785ff0bf6253a0eec1dd12552a062d88be8845700541154a5183be2f224ebc1a314a11b2e0ef86ca8b5716ac58140ed961a24c2012c0ed004a038c49f46e98dd2275a4c9c181030a264c5664217842a24d410b8ac90e41293e1b18a80944f1bcc52745bb8b76289a0b1c25902c5295640889388d071a0c49a459f8b3e24e226fc00d09bd111e3f884468ae707a42b94a4387022e421bfc25306fe2be2306c7710c1925ce3a588830eaa2952492c4b11705248e6a98d55114e2e120e0c1c1126514264b9893685bb02b416e42cd8c1213e42848480833f067c05c82cd0c55234652189348d331d9c34c485f88e2217c468843a843b086c491821c8d67086c49286b280f7095c03d480991fa20225fbc1eb0cee13da496c92d1255145630485148c6f18dc49843f18e121c1c246412f825e0fc2292c525125d046e08d894697eb21541074bf38d5a24d2058c7e1101a0714058892a97e333a42c84bef89a617725f6c05110752fae1f3847c97d3123426b85890c0e2f9a115c97904551a26344893c91bb07ac0f688bd09ae1d8e2688a0c8d131d8c46e860b0d1102ee05d848a97cf15d42b746cb83621d843658bc88087010c5654be5927a11bc21d40438d8e010a5f1c5ef0bc527562b9848c8c4724bc4ea8622975f2ebc49c451589f614522b9c1bb0336181c2b94be1816602d42454bdf933227825e3cc4d18a90ade5e382b7128d2f7628285390f162a845a24bdb99a22f565978ce50e2d2f4e4388d54836b06d44984ab98bde2ae25e6c021003e29e449542b798ea0adc63b4bc98b621a944664bc798ee31d415a899b8e8a24d2490cc75133631da2c2c9210b092f163b682bf126d1f4e37b87d2887b24f421b89a108792efe401891789a61cca238c471122e24ca5dec8030a992eee0b9895f02e12ece31e89cb0c752ec60a681510915035606a892a975f15f4450882493ab27543104ba992622e544ab8ba7973e2ed2295c92b155e14aa5d0c92914b32cb452c4b9d9272236c3db4b9b925e191c3134b998ede1dc424645158ee214542404b91858a0854124822a81cf24ac05280e7127d25460b3800d04b200cc3294395977625445ca8b9e838307244b581c087270e4c1ca8306970f0dfc4c246538916215c41d46518ca2194c2484b858772251a5c1c5ab09552df605980a296eb2eac32b8bac96e7074c0b640a3810625ba050c0a10146122a075c34f128d01260758049091d2dc666a8d5b19d2352c2c88b6b965a34e25b4c2330c5126364c682f6932304dc4c84b5f87fe0e9a5aec3ff075d15fe49c857f0c25263e11a86288d5f0c344c7830a8437086c357893492c724dc17d896305e9271e4e3893884af095c4954b5b87c22d4a5aacaf70006123a4e3c835138e1eda192c003064a123a5a9c03d02d52d4609a83a6969f1b2c4664b4b926a0d4c4ba4b498de227f25a3c6f111992d0e0f5863e968315fc49c4b3f98c231fc6408745189a246259ec935007a0f9413e4a298e421c945144b3b926a1ab444f8721146228a623084908c1b14d451441a38c1a068c49840619212018446c4673926611cc0578ac08bdb19cc2f645a1927a06842d04b39857602bc1b18ae083272d5c5ac8193032a123a59bc16b00de05b24dfc551137e155259ac1390b1e0eaa58cc4d30aa12be615e822d13ed2b9607c848e957705440b5452b89b214ac5728abe950b133c4114a6792721a8c2724997926a20e44cb828294ab126c24849f59272299c6a689f51632295213dca6704f62be46428c9718fe2aea52dca6704f62be452d49df94ce29524ccc27b13bd161657c827b0b091c5e13d871691fb2a144cc451f93da23f213fca8513da09fc28f8c6a8a7f27b429f4687950a09fc3438bcc8ac327b42b049b193da26c228eca850a39138e54284e281532a1405446d584fe27b454286d5196d14f654289ed04fe14f235bca8513da09fc35b48e7950a09fc473466b950a09fc335456d84fe2a144f6856d1921129e13f8a85094d2cc613f8a850d0e2f1a29cca8504fe14e2282ca8504fe1412295ca8504fe14aa26cca8504fe13622a3ca8504fe151c5d0499f8016267a2b5c00b0ad5262e533898a8e5b299c39645c194ce1702494ca671251278e57c89e293c32be44f0459184f6) (ReplayFast.packedGroup 6 0xfce460893883a3244c0e843c79aa60ddc6aa42b58eaa29020e8c92b077e0f2c4a2893507fe0ff41e6893316060744600803d03a62cdc15a42b9859e2e1a15ac6ff079a0f1c46284d3177e319415c88950d0a0e2a0e8c88d11020ffc1e3892b16060f340e88933014a0ad40f58ac0856b24cc05286b1126224bc2d688c509ea0ad41f984a11572124426585e0894324e4474857d08b90fce4978ab311d224e215ac933014a068c29341d196060ffc1fe86ff12560efc1e58945126a0fec1f983c5079a0f1c4628bbf0ea60ad43a786ff0b5a200c49784d30bda24cc48689071216252425088e303a231c42698803126602b429d8c47059e148461c4c718d0a1cac3ae8a0d1262068c5594c39838207ac61c4b03921a24f24b3cca919762c0c4b38cd0903b16345f346e9903a1ba2635c93911d228b2140c28109152f261658347015e0cfa261c4c317911e0e1a3889f11d214643ca84fb0de61e0a633c9390d5a227c474882498cb02bc29d8c4e97f32fe449c4c639232246a62fc67d0f212586165834712c131763038609091911d6207847483732eac0dc8bac98b70b2c1a38a1098b31ab43c74c5383d60702628c92f11d215f431144a7968a129a627c6ff10061f82624ca6914812d0e2db85891685311e49e8451130a3036290843497f328c45164a8d8bf2177a253c4a715191fbe35288190fdd2bfe35287ee951b1e2c57f8b6c864b331c6648329064a203a251c4a31519055e49c86ab02ad233635286c911992f763528832884f109c4dc45f98bf218042484b9397562ed25bdc2370486178254cc4cf137d281e5038490839f073c499486189a6218252cc65f14b126e639a89b90e71073e0e781e1039111fe3a5849083c724cc0e781e288eb11d423f4967863a3272372c6490c8e29b43a484908503166c477411b92ce1b92083c27d0502041c08d4a758ffe1f82295ca990a5526ee5fc8a75137527d653a8717181a27d25b6cb6d15322f7252dca7513e909ee5fc8a7504f527b653a8a5a93bf29d44ef491b97f2246a13fcb6d153227b413f468795322db434349c397f2270a38fcbf90e3d1b565fc8a9916da27b436a46b795322db44f686b691cf2a645b688e68cd72a645b6866a894f2a642534b3195322db4598453995322db429c45059532141226cca9909b11e2e5b6878a8a8f2db454c8546933f2db44cf400b96da002c5bd8b928d8b29d436246e594ea1b92622cbf919292de65b68b7896ef2db45bb4c4397f2325a503c6c3140e26e439a477b8ef6154a620c65f13b92936267872e906b191c526402d806a00b22b6c805159514f65b68bf9153214f448d8b6f0ad90dde5f1849915ed0dd61ba8377104915fe5a0883513d615fa61fcc1b02d930f633f8aec96a7227c49a8c1b11422d4a61dc4d318730a3c5064a3589a622f42f044c1898228d2475c8eb0a4530de09c85dc932b265441c43699142308a04bc803163100261b480088127025c049817282631ab437b41238262048c4b84b6f9242318253acd9108b6364a2b5cb6d16f215aa1cacba5072919361fa8a74837319340dc893096db2db40d18b6e964724c45cb8ba316450d661ac89348e032dac6a546fb8df61c0424645e78bce1d920abc93910ce1eda0a7c157029d24762d68c22858323e428f4071810a0b040384585923a16120dbcbab036e2eb25d3c1b916fe2eb45c48ba6986b24cc0f380b712f507360f3815303a6029423681cc98671bfc6174c31891a2e644664a9b8a562a6654c853b153518465c58b9f181d068e0d1861112651cee26988050e7530be401873a968f253c63646f98ede2d1a379c6f30df21232616c48b185702141834c299272227c3db4c2785be0c42612c9370f1e279c3c946f7926e1f9c3b245ab8dee16aa611c9e5112d308645c8811112d2d464bc823316a104864bc8120957700c455d40ff925603fc60a488398ea220c63b499d9906240c63a8c77182231543a58b7512e7148c5da8bca862f25cc63b4081857e0202184c307133a0c22040c67f062e0c34040848e983f0a641498280983b23fc4d1452393da148a28fc9ed0a3d14b64f6852c935f27b44d744ef93da13ba29ec9ed0a7915b64f6856c983722ac1f48934844308841074aab846a1ce217dc2fb05ee08645554c198882110c1d5406d8466252c03683a6982f200c5064195806e06545b94b9d84362e74497447d888611f2181c93308da0c0a60ac92b006e24fa02fc31100be0c1a1a1c34305760cfa52cc6610996281a4ddcc5518de240c4d98c97137632ac4e68cbf17be33544f78bf114b2277a609c1e90376134c5974b4390362f9a54bcbb9072a255c54b48d1838a1cac5a14785926a197c35384b311a11e0e17e87850f0628a25f1c3bb077a123a58ec4cb17c50c0e4998b1d12d60c0a3b1c7010ec5075e0eb892e982331d43aa8c76981f2edc5bf88c6981b34b469a4b55877a2d5251cca390cf9302e38084d10e5d1e1e3c3878510490f8e1f188ab126920363f386eb101930263ce848d0dee1f82603c1eb0a992ff63f38bfc980b132c2f785e09807095c3124c0186aa1f9c4ba4b5587762d525ffc06d076113a626684e897fb1ff43944bfb8a7616ea2bbc5770c8e17ac2d340eb86b603aa5ecc5890add2f5e486893c96cb054401649ed97b207745eb40a993da02a44c18b4c8153)))) (q (q (ReplayFast.packedGroup 6 0x3c0088151046a16c45388b3f038a336c666814101360474209841d03fa07d42a480e701e203bc511881f02610b9e3f38933192e31946278537150229c400085bf038501963c5806516b109ee49c8d6319662dfc05c8d4319ba2e54497893112ae0e945e18b3309c602a45bc8b8d17462ee45e7852d189a253c6308c6d125614ac5c28b7717122e7c4ce8c4317522f2c291890d1b0615ac4c484ef0ac226cc4e184711266074c37f893508a223145df8803159608d413d82e7193a32ac65f89db1a5a1f1213dc42509a6200c4988c971ac632cc66e8b9512ae2f0c59984e301522de45c68ba317722f3c2968c4d129e31b42958b8516ee2e245cf899d18862ea45e5852318aa24346c18aaf0dfe2afc13d84250cfa24cc5a28cb9151214ec2a88245029208d449a803d1266074c6668ccb00022a0428d8ae709721b4a13dcd2d18d22ccc27180a90ad62de45c6898909de2e8c5dc8bcf0a5a1584626894f18da26cc4e189351a861b5c13d8d531aaa2a941dd83bd064a300453c84fb1642273435b8c450daa2f7c4b38ca9195a15a465d8cbf0dd227d23e2cc4d18aa31a449a831717be354c6aa8aa5077a1f12461cad715aa321c53c484b94fe1f2c14744b9897212d2374ccd717e113ee63f89a31642147c54388f8874b24d449983a509f605340a88ca10356162a27dc935125624cc23884fb035206ac3498ca1015a0a8c562458b88e224342ce454586d6322227dc9330a4e0a641498c8b18c90e96462838512560e942df8c231836190a1d2c38112660e0c4958857126a11c40e1824f05462b1215ac7090e0e2a0205cc2b5126602e40d083a5073a1144497890d08e2168c2d082d1059e2ec427d8b3f125513ee4b88b411272227c356881110490ad649980b9034224ac23884fb05a20b3c5d882b489f711c449980b9073a24342d040b9817224cc2a2846f126224bc46286ed0dd213ec0a4892b015e074c544817d0fce24e444f86ad1022336a1afc35f128d13ee59684d709f62c2a05cc545126a24ac498892f127224cc057846f068e074c01e8a7b073a23142c581491512061448680b88b172c2c2c540b988de0b2c2288435035206ac05c8251158a311a2c5c811165a19f426984d70b1623323e2ccb3064a2c8466a8c7f17e231145b58ca714ae296a173c2bf09be0b9c31440b59266029401e8b65194206a458f402d816a00b22a2c931126624bc4628c971256074c238890b120e27944868545081624bc4628931192e24e4596869909ad151640180d10f8a052442587e70dd231946278c0917ee181c2c686410c7e1514427872e9097231449888030f8a24cc0a481d3073a114449a803d19d20b3c66581eb02fa05b40b98c1b12722d0440888e90d322244424884b108a21a44dc872f0c6e142c4614ce9886a068c498858f0cfa2b2c427863e8f8b1a44596450989fe1f142844bf9927223a45fc4ce789aa0b724acc25112c1090e2858958846f090c11b85de99cb255c5cb4ce3913e33864088c2280cb2ccc0324cdf85321d4a610c89f1841336e6488cd9999e23a449c4cd3800a2fa2667c17316822092666c18709ae0004665c933038213dc0568520998b2ec43ae4a039406224202ec05d083930760a6815119962ec215ac93303a62c5440189e5126a00f449c88110392149c0f581e50a762c4c15a4bc9972e2ed46078cc516e927b638b8d4a8ff70d8c1258bc8856729b43fd80d084f724d44f6827b188a31d463b8c1d0e960acc28f8c0111f331ec47c4c8d829200f40e98c8d03812076303881c88ff31d463b8c1108fd1a4626b86c90d21332e2cd8752998b2a743c54c1d989a307449a4cc38002070a59fc93310ae149a490cc4512422cfa65ec933015e149a609cc6919290c9e2c48c128643331c6648321064e251a5b8cc610e8a2dc2572cae508250aee15d80bd062132e60c38b44884f118c213404d84c2013265bc49b091d01963c58b6d00ca2d5a65ac151029a0b246518bb099632f3c2964caf8f9629fa0fbc1f703e932966a98be31aa930b60a8814d18592ca6228848b0b362ca25b0cb6116ed02e605c80bb194709444c24c2d859230b2650c693045532261688c88993713b45ac4c2b85a230aa64cca81192f13ec585422b8b3608ac2454c9598fe3112649c03d16e5321e24d8be8941f13c44fc464385260a644a24397976a321a15ac6ff100623142698097051e0ad414c8643177e305c3618a0f048a21fc1cb42b589a61bfc40188c5050609f414982b518362efc4fc874b072f22441cb8490992300fc01e8718991f095c5154c8d82fa05b2645c35505052c2e3048b0a9913020c1834c8798d22f2c2918c549377161c434857b0c8e169a18bcc6d13661c7c6268cb318aa26ec6348cc7199209ec3e28c7518da26cc38f8c4d126a32cc62a89bb18d20ca418b827a960732cc5908325190627346218bdf195627bc65f8b0298fb1e2c5c54c7b8f16231a63ccc5718d1162e37e87030b162cba61bcc37036531ce46382c098e331fc6228ca6822b045408e817098731ab46144c0196ae2d640c984990bf12dc6634827a96072dc44ef4ae583ea07f420e4a579a6a32ec5ed4a419796148a4afc78b17162e7a471c31100be2b923aac229060d0a0e14189348ea708a41074283850a257c141474f93de2dac52b89de8bdb204446044a1870a) (q (ReplayFast.packedGroup 6 0xf446287f7014a15ac498892f0ffa152c26985170a5619f40218b13155a1562141c2db09be0bc421b40b59226013449a87ff125624cc4f288c508e20a0c02680b5125e279428f858a850724c40d0864305320a4c3f78c1b05061fac589824317f6206c611458b8fde1e7451c40b5922624d4495893308e2162c0d580b48b17244c238892b126624d4405802d014a2c7c2c549a38fde28e403e879c933b00f41a3890890b300b442c433597d220d4264854e81cb24cc057834703a600f42df85bb038a06a407180e504a2194c16a833e851b24cc0578935068e0a32148c8350c490a361258283051a0a4419f82dd066925be228843492cf32540488c1112322dd4160480b870224cc49a802d0a42202a4b0c92f16fe255c63949279a5a249a4a8cc4b12a1146615f80bd0619035e06b88d9127e095c28c4959998233524a8c8ff0e8a325237bc7e70dee23e64de8796800b2e5c4988bc9000a303a46ecc9b16ad23365d884f68a9719f42a585350f3a162459748cb9aa62d546aa485994861664245481f96ae17e45ac481d92560d4c16d890905e210e240ac57b0b4d202e49a892b070a23141c1847107022cfc2df8c2307d2190a3fdc4910b7214ca17dc93706a60bea3e2c1b1033223723b0c013001e2d42090c1a900260482050c013002a0282383c011001e25422b0c9af0ac113be27785608d8b13bc4d845318d8a14c2374cc4313851b566218cac8d97310c655451d8a3a2de2054c0a916f114b65e8852c8d6f2d8c5bb46a188de2582343c9e3127919a61f88aea8aff1d8457f41cd834207322b5c9e1126515a60d88a508aaf07945b342698e1609a22a4c1dd0cd114ae3b58c968a47205440e451f8c0e2d0a28dc57f1271015e26a8056824b2d04092450992ce2712016c151005913ee147865e89732b5c56a8cd314f11076598851e811b023430844158d0e148a209c939113e1ab441244078fce1ffc09b43ed92621634303863a874b1e2c405439b8ffa302a19ac2d705aa0c9e5d881c284f724cc0f381a112f506ce499846f0365090e3ff879d026d07f638386ca83f3156c37141b3834230d20b7c2490ea504de4f287e0819f24c447b85170cfa163c31b4095970a2dda048cc811889023e23787fa809b244c026408d99ca2ed203fc5bf18450136026890d127901ee11a851a80bb0944562404d9266231403f82cb08de013402e808d126611bc0d088c5070a0e041c189390176227c03d892a811b1684376892b170616fc465889f12710176499807f08de0134165805d121a168203dc6f50b76225a02ec935126601fc237804d0342114449788c5070a0e641cd8381070602ec4bd81e51256074c5c187fb0b760d1c01e82e7185a2d9c37f8a7b11b224240428a4f112e01ec60d81b3019e022404a816e809b24cc03f846f125602bc02681871511013603f804d00ba1bb4046823502290236497807f009a0174046892b12622314047890d126624ac0e980af0dda11bc165845108721fc4048807d0fce325c19a8337188e124c0188b01091a29ec17886a081230b2c49984390fe20c1c188808b05ca1424048411590062b2a048c9330cfa288c32f8bbe811f24cc05786ed08de0b2c22884350b76232c44f8938811b24cc49581d3015e11bc1658451118a0e141cc8381070624e444f86ad11d2230441285bf0b762d040e184f7035604540188abb02823364209809b082a10741f681fd03ea0d9c4ac830707d6037c1a488d880fb19f4193405d80ba24d403f804d126611bc16588c5125602bc0e98347007a236404681a9035632d4128895909ee261459e86530282061403e408d859624cc2378451121a10d203ec09d15c901761c0807f12660e0c05d8399126a0134498846f125e231449581d3068e00f453d890911b201ec0d58521176209444ac82dd19962cf426a803902820614209805d00ad01ee165893308de0e041c180bb0dfe074c49c88e908a225ec1738cbd038e07ac0298075009616fc185830709a6201c527838b141a2b445f4829b0485014e1b380ef060d01361658451118a08cc205840706c6017c183827b011624c4499846f05961144029892b015e074c1d28a49035206ac4c28b3904563074026803119960234047809100fa07e403d813703e90e96486843484f724cc23789350ff624aa09bc09d01ad02e6263855680a724cc237838507020e0c49c80bb113e1ab449586f5112e1f342df85bb1922070c524883b0faa1f7c029407f925e09ec05c84710fce24cc0d08c4f125614ec03f8527163e0e9203fc93303420e041c182e71272215c168807f010a323c4b740b988e209ec05c892f118a24ac09b893512660684228823305320a4c151829f05060b7461587eb1942319458f413792721bfc4018acb046a2efc49589330342074c58a84d308a223a44868137125624cc0d081d3162a134c40186ff07020e0c173885705a201fc4bd88590b7607ac25c4137886a0afc16882cf176207042938b3f03d6079429d81371656212c04b8b41141a0914445887f15ee20c225cc84b182d0e960a8858a85cf24cc1c0838317622cfa002c78b000a2e9c0c9427b927209ec497893108a211c449583a5118a11c4499829905460b7417343a58d5a227c3f386f51256324449981d311d224c44628c970cfa2efc4018c65189e0b9c3a18acb0a6e) (ReplayFast.packedGroup 6 0x14a4032878b0c52207c1728288879b1dac3b384d70ed21db449981d307960f345c38c471996124c16e81eb01ba1354346459187c61da449e457f8eda1da42bf458b94de14922bfc451086a311c0d581a90d2515565c48ba88a971bcc4594531804a2f5a1f1c3e317ad14a65ca8961126101963758b95126201945df88c70e7a1d0c32882c08a2b134c5de44df989a24d46308cb1129e31b418b89b314821c7c3088b03150e1e2a261c55f0a651056285864080cb2afc03244018a76029451c43e3804a24e21dfc8eb19ca105215cc4d3051d010e5488a290ec90096021802507fd07ee53688d483eb33442c841db914a218c3db41d1953212320a0c93302a62e0a080cac918d900960e88043004a24ac23887e70dd6244c499815303a61cac5c182d6804b244c01240e383b611f202dc9310b06191c0804025804a24bc49581d1008611c44998153197a06ac0d489550ce6050405781d307fa0ae40e180311076038c06b809d007207d402b805b03f5028e2cd80a28503215414040e3806220ec07180d6804b0744021802502a624cc4068802804b244c02183cb126224bc495893303a6074402186eb11d21f9c3568471077e137c0008ccb03d6130c1f183e1004a3244390873d09a6200c20087e108422bec56f8be91526197a261c4df125624cc0e981d10dd624bc47487e70d5a227c40c8c9102d62d0441243bf80860744498892f125624cc0e986eb0fce1ab423886f7141628ac1df889f0986324440c816b16821e1a286c7b31479132e32f8a610996277226fc1d1125e24c43f3851f100614ac6044025925624cc0e984710086074435682b919960f8c37587e7192225b40d581a90a42009432944c392662a0424982b918ca070a243c9c10c8110de4ff8b490919101e1e789d885af14ec16b435d891a27fc16dc57510490b5e40187e083a3074402142d5966e123a141c5310a51084e22b8c2a8087244c0214005800a2e4a080c641138228ca072cba9148102ee56b8be915a902e62fa85f7129101fe5bd80b88087010c44f88c5009a11c449980e5126201fc49580af03a61bd43958933034216fc0a688970db202ec1c285f080ff24cc0d088c500fe24aa072c043009a2314238810112560b541418933125e147c47481ab0346074c05786ad113e1f7c3ea87cd0fba241c4858c9101ae0b5c44f86ad192224bc28a88e91266074c0578b1301ca29ec611879b0a06084c2d842d78e420b5c53d83450f2a1e0c3d889d70cde1a72141c933125e23a40d181d3015e1ab444f87df0faa1f343ee8c9101ae0b6c12b8a7b133a0d14518828308b10b6e28b892f11d21ab43cd85030f5e16e45f48555137e08bc39142d5925604040218471197a16fc44f88c50dea1b6444b838501690a0e497867d13ad084e26185b8820726a421b41019266010c356889f118a013423889e50fce24ac0e9892f05b611c4026804313ca24ac49788e91266074c44f86ad0fce3244462835d08e20134021890d13ca24ac49788e91266074c44f86ad0fce32444858907118a1fdc05282830352035c0818101042616fc2de81c503d6275c16a85970f3616e442c8a4485ab24cc05281d3038a07ac4eb8a0b08b214945228001005a070a109c933034624bc47481d3113e1ab43f38c91118a308c1c2821306a620742cb844b08561e6c2818beb0b720fdc522421391d21ab444f8a0b14421bdc2d887af0f621f9c5fe84d104260b5439142838fee24cc0e980a5125e23a444f86ad0fce324429785bb03d6308c1c282831416288437b85b10f5e2ff4268821311261c8a1aec4070a5614ec29b85b1184616fc0e28ccf02fa268a16dca31080e01fc295853b0a6e068c2d882d7184613fc2df8bf70a3e32644eb8c310d7a124216bc92f11d21e6c28187b316750b5634e866f11250a6e0168a430a4101fe44f84070a7614dc29a85270b6201fa021c91300850a3640c857e8393121c29941b389b21b5a021c935008624ac1a3803d118a01342388933051a07244958043126624d40d981ab0352094435041b3808606cc498892b08e20a3449981d3015e24d41a3803d009a32f44bd81510dfe1ff43f7829b12f212544978a810f8a19243d9850f14f60b6c299429b808611c448680b4839307240d089310fbe28e20e4c8051266074c0578cbd12f6071c2df81eb0dfe3124269856d0716283436085b9156a0a6c286853317d223620c3cc830d9502ee49982d505ae02ec66240b5859625ba021c8c5009a11c448989e5126624ac05a87ef00860e040c381a10a4224c4249892f1931061e489893307060e0442b87fd13ca1fbc0e98935007a0b9c59f81c70a5e12542df81eb030e07ac3fe8c49092a1fbc49a856b12620d744974187960a134c2cc850d156a1ecc5de87cb1085010e02680b5122624cc49589e5118a11c402181c9034224c44d181870a7628e20c3c187151107260268471125602d402187fd122624cc0e9890d13ca137c3fe89e50fde244c49981d3126a00f44628517134605240e481eb02fa2eec5b98b411836071c497853b18ca23a42958bbd15a6133c24685b10c0e333c22e87890521137e49885f10ada134c16882cf0f562ec429381c90a76301a1aec7fd11d22a043b18207041213fc32487b30a1e1fec1ae82db820a2362149c93302922c6a021c9e50fde244c49981d3126a))) (q (ReplayFast.packedGroup 6 0x2592042c385010a08d424a870b12721f6444f89fd09ae22f461140859266067c12b8015001a067404283370672243449e845712721f6442f831317ca0b8c4a0489392a224d2239c1a308b6234c21a422195a61242108c2110441050649984730281216e5f4854e866b191c19a485981fa24b22c0c8bd188115c62c085708d2f134445e869690770c6c17b4839913e00f449a482380ea2df240ec54d020a1562406c3e11925202e5fa848a8ff715f446d88308fdf356c6a58b6b17e20c7466a47dd926e0af410a82f88f8b2ffc1d347b188a626423adc8110eb51ebe3518b4e8f2f22fc39d4795846a1b34185478b954619fa06ac07701a91e1e4be82fa8143020c0504171968215f40b84677926219dc31b45e79286179a326c2b10c9a1242370c9350d5a24d444f86e08f0b24d437587848eaf0bac17880cc8c0b24f422889790871139e302875709cd1e0e1c388ee8ec324ac1a980608eb722e461147599266215c4bd81ab0de5172649981d30b911c8e24586930e332c9c5f642f5926e263417a471197122c8c5d28a968de724cc0e988cc8dcb1ff437f86cd0e5d0da60aa836885b30b6461346dd891a1e7441146d9857a08b431446d389a62ef22a3cc391271023654d88fd169a2d845c58547011a24ba367c18d15791a860c68037199d1a364fc8371099215421e1c8250f6e0f0c35340fb98c22b2407d43bf8cd60efa344cb9708390c5e62583168d070e14209467b926e1dac505434b869624aa339c6c913f919b61be8b5e8ca319fc4b1430d861a201c397464387c22c1a30fc6f30ad21232308c9271ab1053e0a783e107ad1816536875909cd17de49a88a9072117d649a86ed0eb516e650d86048b231c7c4e642ab87b20aac4a2458b8b3e12422bfc1e114950e761ce80428a971d7c46f87b10261152651789348a47145c49843dd927227e441881570db90a1615483dd050914360af847307ad0ee61dc83b7128d12f63af850c896b1e5c30f876488f311642dc88f888bf0f3c41b406d88a201b2204cbd31aa50fce34185b087c72b4c5048af6879b2c4424643cb889e251a1e2c45115f90e7649a89e70ed603743e9867a86e3218c4328a0e86df113c004429991d20d7211ec7e70fa61f820ffc4510ec105ae1b1833e825b328c24540fb98da32cc1e64025918a244c012404f807a0d1c46c404d939e24c2012c02508e224c4497804f07fe0132012c931125e013c20583ff07e624cc37f804d004a1db43b4875f0ece1dac4f38451047a07fc01287d9125600941f9804f07fe102c37f8931125e01343b6875f047a24e43e887d70ed61d9c584803d073a03ec60d8c230b62133c397873309b626fc2128245078a12d207dc03d161224cc0e984510812102c0a483e3192605ac59b81a9031a05f40928ccb025a0e041168a7706e2238c1b7834f01f620e20ffc93505460a6403289050fe224e42548a3114e2227c35687d70fa2241c495873d09261b3c5848521041a29dc34b89bf143e01ec53286d309fe25742ad81ff0a910f1603d845f09790e7653884cf0e661c4426d423d809e0ffc1f983c51262013c1ff892f009a00943b6876908a20e7448287f10746102c1f989390a4603743eb87d1120e242c49588110dfe24bc58484cf01a2136c399823d137d0f1649a8ce312710096498804f07fe24bc02680251271013649e86890ed2013211ec23d007e24cc0e981490e2212d423c866d0a9624cc0e98149078a0f2c42d820f02fa332a2a5cc23183622745a983e31682068c46a840f0a9114c65f889988a53320c37445098582255c49744ab925e239c25544df8e8a3132255c95705810fce1f9876b0ece135a250c933015e2a221f9c53112710f8e6468932879b24d4625874518aa320c3748b70873309144df439197e61c621bac0a5158102ce49981ab016625ea18bcc610e8a318a173c7470dc9013e489804e85470e141f94299834610ec21a89390fe20e14356889f06ea152a032c4a10869013e5e18b3309c62d145a68a9b0dae1adc4988b9501522e3c5d18a9719620194626894f125624d401e83e3126616443b6800b131215840e988c50ebe1d9c3b5876909ae360c2288299070a0e641ce89a707220e0c1c08c231a86358c6a989391a5a215c3ec84711836162c0278cdd183e0b9c6308599193a137c18b80231482064c28442998b2211c42c883e31266019449a892b053201941f185910eda11443b48435118a24e43b3876b09ae1bfc3af892b126a00f449989310a4a1f5c3e884d109b6302c3998241084a12d425d837300f62cb2032c59108e20f8c46287670ed6135c0328385134e0fca032c0650b2224ac49983e3053224c41f18591125601941e687670ed6135c37688c5095624e214cc29905460b742bf44ab94e213443eb87d109561c4439940658b2211c403245098f161842032c0650fb20f8a032c3e30ed61d9c4628065070a269c49c84d71181019659984e3168a2d345578a9b0dae1adc4988b9501522e3c5d18a97001626245e18cb10ac2312c4a78745136a16441f1875f08a21da46c1876b0ece33743b6892b126610e421a892f16fe2e245d48a4118aa240c37483cd1272358c5bf892f0fe21d142288cb30fce312c5e18933118a1ab4254858b0e7a337c1168c6118d2325436a8cbf13b6254c5f8859313ea2f54284891b1232) (q (ReplayFast.packedGroup 6 0x244629a85110a2913ae3ff84ea921f2044464449f90c6127a481c93511522972197c8db02050cae197832b07551ca64018728878b04e42c7837d07891ef660289cb163910ce66387bd19910bd6219842d05e923ee1be881286bf215c245825d00620d7a2f4c58f0bd1239e59484d30cfa239a3c6c1530e55045637f811481e71bfc07945f3968a17cc3f547758e2232c22f1c89f0d461e32283c3cf071e178a020c7750a0d00ae015804102d923e63f888db0879129e25388c6895f12bc38d447d8bfa1792234c017002224f41c0859c83ab075423483e708f9208e15f848b0a42208a477c9b3136a2dbc636408188a202023cbcb7f0e211b363668796812b2a6c04a891308491b2640186c90df61cba3aac48b0b361d52475c8bf16591b5e54d86d691cf145c4028558869b1bb4265432d926e01dc196834d05f1237e3fc8a6c90cf0b8449b455592721aa443384da800b0014520442592662f0c2aa8a4081e7045445e8425177d032e06580f306211fae5a68b608a5b32c429685551781136e26d89388c6724dc05e89628c5f18bc31985dc8ecb24d4495803d06a61d84024425384a6083a36ec9370eca1fac36e429383420a4a0dac1b5186d11964a38465077120ae4f489388d7b24dc3af876483ff102c0ff443b836219f433487ff08751a7e35e869f186115de5d18bb885c324f422882bf08710b7e437887512910a5649e82bf0c09033649e8933019a06a449580ab015a25e4228824b08e224f213ec89f04f904462c18576819b24cc495893d015602b44bc882b126624ac42b8001015a24f4163853b014a02ac4bc896b11be022c28b85111652201c2288605045a2bb41708939125e0b8c16f8985056a147c5408669099a00fc4df80cd022219fc24d87c517d2231414a8c0b084a245a46fc67d0a2920ae498847111990a4649786a910560a42170c93d08a218141708aec91a731843a28c12919b24f40d08812916702944df44eb8cfa13aa458c53b0ebe2ff2301cb5716b217f4301894886bb24e433d835c915f22f45f7455b926a02ac42b85b5042a25d2244c4890ab60dc2382c705127922ae49e84510495229649e85a11342092a447c22913ed20e65a081688dfb132437e427d9072306c13e8934807700ec0c6816c8f6f146c4e387b7183605a241dcc1b07c2308a41bc23b0e7109f64ca827c902724f4229824a84fb306c41c827c8e1322c444c8c2289b71edc4e48836836f06dc25c410d821a01dc066438d8e12136a1bcc379071919665ac8b5717562eb40dc865909d91fee49b807710751ebe2478977006e2dca1c6c38d11a915461478551048a12423c3c78702d915c62b882c08d1732543458c768ae306e43d7447b8e5e11ec39b4035926a00d42b8804902d91fce5f18c288fdf157c2b28a5c8fdb223c55a878e87fb0ff41be894a8e0b114438247d389a6223a239c64108e618e22fbc4b10bed1ebe4ab8b751262000c0db848e8f5724e44088bae8cef19dc62986368eff13fc29943f78f2228743bf8a0686df02b4019835e82b7145c2a7414782b6051c1fb836e8f2716b445c8c228aab06844978b7f0aa91e0e0a48c928ceb07ac33a81c48eef1fb43f28a6c8e9720d449740d5868a035238cc8af117629b2385c93d0a42040a132c2651279052e1f085b50295101612e84048dfb1d0c33042678fe22762132c37d08da0994133852101691bde3a18a8a872324d43f383908dcf24e42be88a108b91b763c9825712111b4e49581d301a513164998bb10a4d12b625684c509b51ac66538cc113b62f7c4f787ef13bd148e0f581e50a461532345cc9512ce1d2c63a468583d607b450a467397aa0c74668443b8a2e2b62146c6fd0519040e49e810308750c4e119836b0625179e2d6875a85e7030c06282f28b4b134c45f868a81ab24ac2d280d5091d15e626a88030e5d0f2e22683ca8a0f13e428384808297052c5674571806a2cda2a5c209040e02ea29cc57910f620f21a1c3670685147628e8b570152138c599898116b112de22d88fa890f24dc495893506a61fca161c93705861dda1f5c93511560faa23cc92b007e12da1e1c72507850fce2f38936850b0934142439d873a24da1e8c7d30db90efe1df892e859311e449b412d859204b21aec35d127106ee0dd8570811b14e4046435f80221c621abc9eb07e50cf63fd89388677204c3394339917a2472187c8130f5d0aae12682aa809f013c49542a386fa0a8a071c35701c50b5e4ce892a83b7076c49c42bb94fa24e205ac0b51279098605782d6826304c449b41a587060694595424b927a1b9c21a41a7976624c2039c2d1035602ac039419f9262121c31f419d859e1e0a0c9c54b126d0486007812082830d7c15d401d803a00640c940c98046007c0c940c18b5a2322042c0c101920e9a014c03f1211005600a89110051005600a8141125501ae37b89368053005413382650052067419d8339061d00a6499801504ce099419d833907a2243c0d34015802a244c4994015802a24d412588bd06760cf43858ab7005207ac0f381e509a6200c03585bb125501ae60b87df051d00a6489897a802b244c4998015066e0cec19c833d0e1624343ef87d5127a168422b80290d621a144bc8261022a134c3698235010e1eac1834029819200a4035401592260054009800d067624cc0ce8085121a) (ReplayFast.packedGroup 6 0x31a45ef8c9513de17fc4cc40a79286202c053496f8a5225bc405c745178d1d2624981d68caf0b1c40546558caa1d2432b498b83ea262a4e0caa10fd526563578994937b046c14149b9997626b4638474f939a29ac5ef874e934b1abc6ad8995932a0a0a4ccc6af17e2262c14149959252046a4c5cba10235262669a88fe927731844db84df118d1ade5a686b68e2f1c5c6a6492d96d627c247fcb6b1a99234e6608cd6918732fc4e9472d997e335a005c00b13491bee00589888d5f360c4c5464d9b061cb208dcd830235120612b848089171a4c245430d8d5e0c3230ac64d127101764cc893c801b003402e40a3801a028a233c8d31271105620a893088770afc47f419b83361bea0a3c1df028d05160cc819b0875050e0a2814281c7119c07140418c2a010215ec24905790dbe006836e8d971b2c3ca46c98d3e1b22010c02112761dea39dc8bd0e750bde17b89368d1728dc47a40d5992a1a2c10588c301a90cae38f89d085ef0bdc60c832a8ee724d4625877291a71aac43c86128d63360c49e89371a861ac4455899511a51cd6424873489170af424548a385e20bac3f386ad1145042e085892c80ab015449649b59276123a451cc9112111e1649a88a30f0926ce18d8b548213248c08488ca83b3062c0ec8cce93632d040d24809881225d427889a88f0b24d43f387848ee731544694711946e15421efc935127219ec49b86ad11d21f9c44f85b105b61dca071c3df01c503ee49a874518c2312c59984e3101202a44c486c5136e360c49e843516fe02543888cb101f5259e5fc893482af24e4474815713f2280a2ffccb30bfd254e0998093075117fe4a980a7197d13ce65989d3139a32fc18e8c9d0ed503562828322814f250c4b386d48043008400f80191256029c06a443389e610cc2ff41238706048a2ffc0b90bfd1e5663081010f2d0c363ca830c933b2e7c364899d18f926be61f8cce9237315c634891a8f0f24dc01e87868047008c0108882935b07cc100847e84170824105847e8f2f061c26f876a86570cac17d47218e4224d22c2c52b0d321232199c937193e0c742c242f7926e0eac60c897700ee0ccc17b47318e621892296c0a90f2e14b24d4cd531aaa102458b89a790ee2b0a20ac64908291d3e5f88d830e9d0436086892a93470df40a5499f9486122a456caaf1256141402d84b883bb13fc32481dc893f22b444c849e933b032425c499b90ca218c56149919732264211dc2df092108be11d822e8c9b2bdc502424b870a205c12544738a1611ca22ec9d908ba19322a9cac30aa526660338120932b025462a4991859a12324c6c091194d25965a68964930b080410389fa86f30de4158849093071444026496b992a1b5214cc9390d5a0a62365c1010d951dae62a876a874b31f41d2476b91fa25aa358c937193e1ac216dc93911d21dac06e85b105b5260649e845106fa24121ebc5b507ad077649788e9094a189c0ee86248d97061c58786ca88b31d7c22c46e5916e1b9247fc44d088210e246dc6bf17021c4242ecc5510b9219e3f888e911b6219a3b4c1ab16491c7662b88fe845f08bc38e43ad8eda1da421a43a9875226a41d6497f9266029454a497d8f5e31ec5e688dc865f1fc419741cb9266072c4bf852e92eb354c43b8d549107220c4cd496f8a52259c37445f38d3e17cc599494f968a253a4b5c1870d96259e5b78c6889170dbc24548c98ed2246438248598afa24e2257c9350cbe12bc353469f8d3e2d8435b89830dad20e65bf892f12e621644ab8b9718f507760ee88388cb710d449c83851191195632b86550cb61d1c4a4496595422d82191caa118f501be406806f16b50c7e4bb831f06460eaa2fbc5f71269151622882330a891bee0cc86fb1499258649e846d1199257640387fd01010b9e17388348e431ab43f3872089971ff4265495183d6145226cc4d916c21adc4c181b2929f223c5a686b70be62ccc0d94775933e1dd2490c8090152262435f8920928b2024054898916462482365cc850d951b5664286d48dd33214374494399061b52477cac911dd23f65648c6e918f253c477485d929e31ba42ccbb71481147628e8b8c905314745c7400b8a3a002a054c0a9171d2026054800a8f5f2db446346c996da2e2a34fca9b101115e654d88fc89b313644044285850a24d21dfc69f09190a46414829083d305243d7414783d21b220a1c143028d01460288578811b02341df476f90ba24da378c8b719c1010629a804085270a4c49945e390b224aa291c1ed0a450dbe127836e837707a40dd437586ea24ca1a8c5e3126907561a881d485570aac49a430f8de21dbc1874927917a2efa3bac9890ee91e360e9878c924332c427747758eea13ba48ec8bd118123ee47d80a9153623f247dc00b16fe2e344c486c512262f0a447c4d911f91afe4988b9512ae15da07ec0fd00ee036215ec2bd111d19ae46283ff0bb914263358508862f0c5c49a435992561afc1ac80d28d1312cc38d45098a121a2239cc69d0fb61ce2244c4890dc521764748c5887eb0e3c1fa86408ca324dc15f865085ab08641f082d4906f23ec49e441d88a221720ebcc0d127906de160841d03ae06da300c8370e5d132e37584ca803b2d5c5ac801d0c020f1a48dc92119291dce51b804286771bac3b9833a92332f144d6893c812332540488b6f1231))))) (q (q (q (ReplayFast.packedGroup 6 0x97c1ec8625045a29dc324805483f71064489893308a2068c0d08931126e0afc4c389390afa219c418821b1006074c4828443087607ec4898933035206ac4cf880310ce15f40d1870f0c0e12342b78139058623141ff88c08587068449881a308a22a3c1d38521046a00cc39b84c9067d07ee35983b908ee225c3bc88c50fae0b0c28b87a307b22a3c09c8be701da096c5cc41278b5a24e42be893514ce241c40186ff122624cc4338baf0436228441886e7034224c40d481a308a2074c30381270a76029442b8a7710e221dc0fd83b70afa244c49981a11262068c2c4856e876f1234288825f0c4a1d2c1f184c90959049e37f89350c0e241c40189370886244c4998867114215f415f81a11262068c1db813902662f9c3ce848d0ac6097c22286250cca192c3a5890b0f92049a1dbc9131266219c2be8937057e068449881a308a2154c0af8b5d144a13dc1db81ef0afe2bd405e832d05f22d5412b8a5e844324c418083f5044107ee37f826112161f9433181fa8ac7144449b8adb09021e2c17c45538dfe244c49988671142068449881ab130e068c2288897118a22ec54786950aa62c9c66583b7093a15fa2a9c8a10afa225c44d88c50e321a5446a88770cc512b64df868109e1015602a8b5487b3244c49981a1126206ac4c381a30a422c9c019897f17ee2b4c19f420f926e244c499898700420afc22889050876083c49c8867175e086c22183b91272228419c43b9922624cc0e98353035606a44c3815f06fe16d45678ccb10ae14841ec80330afe265c08988d886cb133c12d8ac3137d0cfe41a85970c490c162648563137d096e24984ad03ae2bdc53b420f922624cc0d481ab133e200c37f89390afa22844338831175e110c0d1845114ce1c5438781370a6a1e7448585410ade074c09c820f0cda2224555420f922624cc130880310ce15f40d089310356261c22888971136231454786950a422c9c1db8877128602c42bf849d0cc5008649c88a100420e141be8338835b142c2a94021922624cc4c381a9035624dc02287d90041049e25985f4823f244c49981ab0a422c9c24985b101eb15f44898933034224c44c381a30a22097c0e9862517ee25fc569874a808b096c59c4021922624cc49b89871272219c057811f126a1bd41a288a10afa0afc0d08931034611444018127004206b440c881b0f3a011449b8913126624e40d08931023e24d440186f50346124c2d885110f5d01160eb822d14ee083c44385410dee144424082cd15ee03d430986a90922126c0e98044841f24e440c881b0f3a200c4898933126a1bd449b82bf034224c40d184510c0e16c42888481059a03d43fb81d317ee2aa40228ad30936240a0d6c021122624cc0578127144a24dc15f898708a22414221893910ce10ec08f8935114215f42728831043606b41168a77041e0edc19b8a73028106b609385ad122624cc2908493126e261c49c857d1142219c41886e7023e24d415f8451120a299c05786f5034224c40e98bf712fe200c49a88a10afa068449881a30fbe1f3418081ad071e197c3448490835b068449881a317ce12342888ad303590c0632487308043049c4018913126624dc4c38939015e047c49a86f5068a0afc0d089310346114428b8a27060a075c53b830110361e7401085b3110e15044c886f70902074c53080f517ee25fc551849b136a1dea010c935144e206c3ce8913126606844988517015e1bd449b834511420afc0d186070b62120407a86d30fee074c5fb8aa315521dec0108cb70fdd0c0649b82bf08a2244c4998987060a075c11681271272219c482811f0afa2b1c1078265060216cc33b4305922624cc0578127144a24dc15f898708a22414221893910ce047c1a288a10afa124c1828493126a24e44898933034224c428b88030dea068c3d785b0860b20c41808265067e2bcc1b2830507721fa236fc7e50e310c0649a8939144e244c49981a11262145c4338937068a22842be82bf034611442728831043619dc2d785410f3a264424082f906360c045aa87e88cef24e445086e7122624cc0d089310a2e200c4c380af126a1bd444b87df0f9a074c5fb897f0a9a1b7c01f87df122624cc0d089310a2e261c4bf80af17ee1dec51381a309fa20142af80d6824f244c0a48932823f24e4450811f070a0df419c411f922624cc0d48987035602bc49b82bf0bfe0d941a2825115e624e4450857d08a22be4482843b03ae219c593844300662894329894712c6047c1dc81270cee184a4b1cacd094119de10d82868c6f358c494458d87e20f322c3c57307e215041e643199262161c18c81a30ced0b16498853b0f3a2fdc2c6863684cf24dc162821504ce258a4e4c6710d0225222a1c9391032150a4e3c5c1137927160d08931028a14923d7c53509022b6c58046ed9a5a2a7a225c44b120a04ec3f441ad834606b420a8a3e8b032e540f58aaf0dda31ec3d788ad0a96126c26985808c0f14dc54243d18c12181c62e8541099e0f424dec64d1379035664a802301a9201628b8805126602bc3ef84f717ee148c569848d0b6206ec24849c3916e20441b48471038126663f88c02821f32940878922928700cc2cb86229017201456586c70a4913f627e860c8a47201429b84cf0a450f363ce83cc8bff0d1c128833e82b324cc0ac81a9038113ce0808c5509e6) (q (ReplayFast.packedGroup 6 0x165c01981d700021e74096815f17ee25fc3c8868c83a3244c49981d3038d06ee49989c302be07020ccc86510c606b434641638dfe200c45b8573120e242c068862511aa198c0b184f9055a07420b1c8cf11ad05564988791026f074c5fb412d9142204445b89310de20da42a08bf71305042e40886ff116e0302010c90d0042244c4998471021607940ac81c102ba166c09b410b825a244c4998471021624c40aa845100420e142d18435016a0eb423482d1164e07040f581ed127221f44458885070a14ac4f2890b120e11442be881b103216c41e6879d0926166c0ff8803189e133c0cd884b071a153439982350846124417387e9143e21ec3c4850318a218c42e1881482ab24c449c88a1021623a42be8913126611c40108469026e0b4459381c103da07ac165876d0a5627944858907025a200c2a188910dce2ebc2a08b3f092e1e741e6848d189e20d426787e30f1218844258665047504de010847108d21144489893300ba215c0e981c6825b008422882bf08e2244c499846900ba215c0e981c6801307bc0044127824e24da085c10b12720df445083850671049e05e8af505f1047e3f28662821724340108937057e1144238843481eb232c085892280f7133c1c64021804224e203cc75f059101b61288af280bf24cc4c38cdd17be27bc3578283023624a46ad870117e225646538c9518d21a7c2128c54804316b44898933034224c40d489870346114402f80210a5623a4559806d070a206440b881b0b6216342498af70b36047a036c91312660684498802111d215f429588a1035601b44bc854309261492036c1a3122624cc0d08931004223a4559852b00be22842be806d0816252c5ec8af70a861632036c1a3122624cc0d08931004223a4559852b1142114437f80f5122624cc2be805f00420684498852b11d2074c40186ff03462acc45084510a8601b443d887110ee2bdc264858d0ade04e403c8235074e19b403d406d926606ac0d489870346114453b88570a422c9c6658493159a12340b1856f184604e403640f5926a1e1435686070a7206ec3f480dd01e9047e53b81d681eb08d430f407b918a308a03cc8a10afa180439b88bb048e233c12086630b9501b64628694804301b41c28817004101b6486802111420df419c405f9142017c40b833c80bf017c474891312660684498852b114215f40d581a9130e068c228806d070a206440d85b10b1a1e74249859b03ae29dc2338613106a086c312877d0f12124c37f8607126a04b4627406d9142224202fc8a100be205c19e405f914200841c2837d0671015644787f7157d00862d686ff01ea244c49989371272219c450857d034224c40d18021104e017c01086ff126e244c4998987127203d440c881b0f3a0afc2288905035606a44cf81d300da0154442842680db200c37f89131266261c49c881910361e74433857d057e068449881a308a216c42c684cf04b60e341048649007e189419f82ad1165017e49a860f0c0e16c402f840b129621e457b88350b29017e4898933034224c449c86ff126a181c2d88511104e2284307880310ce15f40d1845100da13e412f8af714ee1ebc2904055922624cc0d089310a22066440188670afa24dc0d481a308a2017c5cc825f088a1894333864b0c921d2c2648055014a215c11089bf14ee1a0443884f080ab0d4c489893310ce15f415f845107b208b402a8a7680bf244c49981a11262144449b83530352068c2288481059a017c42b8a7713661f7202fc91312660684498851110ce15f449b82bf034611441ec822d14ee08541de805e80db18945cd864911da221446b402190061bfc49b8913126624e407a881910361e7415f845110ce0084450857d034224c40d481a30c26086c093806d126e244c49981ab0352267c07989131266068449881a3126e24e443380f50afa22843098127035206ac4cf8353004204dc03c821b10321acc35a847706e61fd40668199122624cc49b81a90356267c49c80f51032206c3ce8021057e068449881a3023e2e6403d8114823f200c37f8563189e0b3424d8907110a124424384c90e9a1cca036c9350c0e1aa42d881fb081608cc4a5806d02aa2e6412f82910006238c14b875310ae047a0fdc935120e200c37f88a10afa24cc0d08931034607ec12f8625052223b425986f70dbe1c6a0fdc9350dfe206440d879d189e1c344934155922624cc0d08931126e0afc0d180cd0ac501e640186ff1272206440d879d114215f42d8858d099e0e3401f80790852108c39b40798d6620d435c8625097e095c03c894d055a26fa09bc8030dfe206440d879d0e26181c09b85b1110a097c37b8290824f244c0e9893280bf158c16688070ffe017c5aa40f5922624cc49b898708760afc2288905024e200c4898933126e261c49c8867175e15f445088310dce0afc2288905034224c40d481a303a6083c20c81fb02aa16bc2a0897f0f3a144412f80f5088a189442b86670c961d2c53b84c915a621c425641fb922624cc49b89871272219c5d7820f083211440d181a112620afc2be86e7114220c437f8803035224140fd853b014a215c1bf8a77112e226c43b88c51176241c547813917ce0d94246825f088a189433183050e9507ee489893308a2068c0d08931126e0afc49c857d10ce20c4401835303a607ec29a85110ee2) (ReplayFast.packedGroup 6 0x2ccc3fb8abf09b202a449981d305261afc6588921126e11445bf8b8901ca23bc38f8d2d12720afc02e893112ae2e546a1831d05c222ac22181ab01ea244c49b84510032137406681830b9100664018019117a1bda00ccc9f12262f0c02a802116661fdc55f84d9015224cc0e982930d7e32c4490893708a22dfc5c480e511de1c7c18e879513a234b406a8773194e256429f8c4b1ac6200c45581a305c2110c49c843b12620afc0a48aa1003207ac0f781e1037a04bc285841502c2244c49989371156008464f8bc300aa2ccc3fb8abf09b202a40e982930d7e32c4490845116fe2e2407288ef0e3e1e5406a8019037a07840f781eb0ee6329c40181a305c2110c21d8d2d127224c415f831d0292142c3248415027202144e889590a7e312c0d18d631a8624dc0e98493004e00dc4f786b10d5e3374141811b1252356c380810f03e902160e18001045a027c04283f902fa031c2ba81710f3a0fac2a683ef099e09ac4c8814104d1058609c81630412081c0188add09aa058414741638386311c54782e907f215fc5798cdd006e1ac2097c4d916fe2e240728773194e358c49889571a862c5c4f786af0506046c4948d5b0e0207d465d891f19660c5c2c082c081eb24d4626803d06a6122c62a876b18c227444018c69025e063410081f3040626b405d8c95194e256429f816303de07840de8aaf01ea141419189ef05821abc6318283123e262a0c6c12f12262f0c010893303a60a4c59987f7157e136449b845116fe2e240728c55057e017445581ab091631846348c9f00aa02a435f8cb1124223bc38f831d0ed627441a9803d03460b84221893910ce10ec6968d43029206340f781e1037a0adc64a8ca712b214fc0af8b1713de1abc141811b1252356c3808bf119ba0944579857f18320f943c1418d922624cc0e989370292033427b4163800624cc0e982931262114415f81490fee13dc665853b14ee08b456980931879057e49884990c9210542d481390c4a2d045dd817d0d9d04be489893303a60a4c498867c821f32ec65984fd101500de24c83c7021e305200ccc4b126e24cc17084431ac634b449c8451057e01740e981491996128453b8cdd0d62355445383c707760ef400c818d006e07a40b983eb025e049206ac80301aa22f437b40d5926e22ac0d1891312660b84221893910ce10ec22882bf00ba00840e982931262052406a893706a600f449c8451057e29dc10a8af9012609d401d816906ee19fc5a0851b04ce0be412b829081ab14843ac885703de07840af8add005e264c0bd83770f062eec28d83e5168203520b0c54f17d22bea0afc1ef126e0d4c22882bf03a6052413a82710076324c0ba817d05ee0cb455e415d858a2b4a020c93111e6142c020864907da12320acc79d1321035610d86a9106a031e3198999024d01ee630891317860352010c6ff08e2244c499802100f607940d081c102c2115c181815d02b2166c48688b90cb501ee0108931018e244c4998939102215f447488a10a86224443188650a56161c1ee8a1703a6058c0af846d12fe142c4ea85410ae61e74401807b099e2b644df89070aba27220b1c9310a1614ac2a0857307e2242c4328863121e241c41f8841158618e43bf87bb13910556498851711ee0c62096c6710d1d01ee2b989d50f3a01ea085c8a10bcd00262068008818f031c1be8939018e0e144508338818f24e445080211022244c49980c703420c0c3c940c7921a00844898933018e11b449c881111421e4a063c937122624cc085843b057e008449c88111142055421e843511f2110c22d844f0f56086c06388b90041031e09681c103c2058c06385ad1845031e49a82a9126e0d4c1558285132e049c05e8361018e0dea0b1c939102222842be883110c61b9c498890b0ae6241c533879d02c607b40f589310a22182411088df1619058e2d5848c82ab24e4450857d0042204449b8913126624c4085890b0ae60afc0d181a9035611442458045087224d43f88a6709ca1bd448389d90f3a086c4318865037604b40aa80ad0502243c2a0851103f627e42598163009a189c33889c904be28043fc87e083f719240e8c4f90c4d055649a89070dea2284498890b02aa27e4259858702c6144409bc931026e01320b1c163126906ee49a89070dea228449888b5107e210407689f90966161c288863b02c719142738a010e3504b60af8368821711c401088b7126224dc15f89131266200c37f8939102215f408589350dfa04b429d80a5015a06ec49b8933126224e44508811126a15f415f81a30a4200040b181a30dfe200c49a86fd116e24c422d867d07ed058e21c87f110622614431886502c506ee21e84350376299c22d81eb07a20fda096c91312660744498802112722284408810b126a155437f88030dfa20d42be8937057e244c49981a3025a068c010810b126a1bfc40186fd116e116c1fb891303d61722096c4390fe2299c51681d302aa057c09641d183a6071a085c021126e244c0e888ab126602b4052853b127222842be8811126e24c415f81a30a4200040fd8937042a0d4c15f842b12020bfc129810a83f710e43f8883110c621a4432816283a3074449c88a10afa00844088937057e244c49981a308a210e43f88831057e244c49984390fe215f437f8803004222dc4988573120e242c068862503a6))) (q (ReplayFast.packedGroup 6 0x1c7c49b843b03aa052451281ef056e006449c88211a5a0d4c01e82bf063a074c0e381a903560254017879518aa31844e88c69192a329c4ac80510a7e07d44968045008201b466e8bdb1a6a1c5c6ad89bd1252358c4d14045926e0b82020cc19128e0f940b640318e02358c4d2401b88e2006c4898933006202b405589788063010400d8385003224e444f8555122624cc00d81d3038e00643fb8293029206ac4988bf703461e442188803008a200c00c89131266074c498814917ee006c49b82bf0fee0e7c4bc803117da0a5c183808b009a0cd449f40459262055418788f70a2e057424840418036244c4998471008202b405589788083244c01089330b92079400c893103d6052440186fd116e006c1c281d3038e068c216879114b2126c49c889f13f226ec26d821b0ca206541e085d10de1006e2388913126600642288041081608cc01080451272219c004889f0036021449989391022114449b82bf03a6052409983b310d6024c5ce83b5018a030c17982f9088610bc0e780bc810b244c49981d3052624c43058019010a24dc489893303a60a4c498860b00320afc33f8aed0629006e489893308a2074c149893910ce006449b82bf086a068c0428937057e01041198913004224cc0e984510292102c0228939003220444338009087610d40de82e10886006c29d8937057e08cc489893303a60a4c49884510cfe2bb43fb801e810b24c40018c5f1459014665d80cf1965007e33e85148037006c00f818902660ecc04987f3076a026406180bf04360814093404588e224dc22882bf008a110c4868904808b244c499804103a6071c00c85c903ca068c49b81eb0f2224e44338a2d000607bc0a48a250466102c22882bf008a2ba433f80bd02660ed41d94045922624cc02081d3038e00642e481e5034624dc0d481eb0f2224e44338a2d0006052444f893112160afc2288a55005e07bc512823308161fdc022867f15da04dc11c8a6314a6127c3bb871a808b000c49c801f02660ecc43587f3076a276435180bd0aea2bb43ce8ad2808311c400c89131266200c37e81d3052624c449c881110ce227c4fd804511e6182c19d80ed0082214c426819a808b244c49981d3052624c400c8451126e0afc21a81a30cfa1e4200cc4710dfe006201bc857038500be499814909160af41b780ab038500664868018804f24dc15f89330292074c3c383e5007a075451285c903de18cc05e821b05f6333a00cc9131266114449b82bf00ba006407183ff06fa1c144c0843b0356009c202823300120d7c26e825d033a0f6c17482ed019a24cc0e98149144a17244a3818101a60d8408982a4804f009c4898933126e24e400c82bf08a2017438281ab134624d444f81a306fa0ffc0e9829312621fdc401802f057e244c499845100ba074c14989310fee081c104850b082a04e454781d710ae00c449f85d910b500be01b8d531aaa2a9458b88cb10f2197c264831b00ee1bbc11a866d15da04e42a6864114c614ec19a802e806f244c49b80cd193e244c5e1805500422ccc3fb8abf09b202a449981d305261afc6588921126e11445bf8b8901ca23bc38f831d057e017438281ab1346312c3b589d11a5a1dcc65389590a7e350c4f7893503460df421d893112ae05245508a250b9207bc01b83ff04ca0d142868af3108d00de66e8bf10e02356c4e38d571a8e34d45ed8cbb123e32cc18b8581058100be1ac871a804f244c49981d3052624c433e4019993e244c5e1805500422ccc3fb8abf09b202a449981d305261afc6588921126e11445bf8b8901ca23bc38f8d2d12720afc02e89311a8605246b18019070a0e043ac8b3f10ae070c0f581ef03c2068c0d5842d006200bc01089131266052449b82bf08a2017400c838110ae070c0188b3f085a1d640f081ef03d61fdc0e98293127224c444f8027006e000c022840b0466254c328867f04362ba457687250f962b4a022c037000600844898933029224dc15f845100ba00641c08857038600c43ac81eb03a60a4c49887f7100613243a186f7127e1cdc4628565046a254c61e854e805f24d462681d506a61e1c4cf87fb18360f9463080bd0c66200c17a82fb04360864137827704ae2eec26d89af0ca600bc63a8be311ca238426a81850302329424783a9011208d4232805108f6127457988bb0e32252466e84a5081e056c2794037993e244c5e1805500422ccc3fb8abf09b202a449981d305261afc6588921126e11445bf8b8901ca23bc38f831d057e017400c83810eb207bc0f08149167e10b40138c4b0ed6274462a8857038600c40d581a303d6358c69689391262255c5ca8d43154200dc022840b046633744a98bdf010a227c1c284150baa176c6114085962e27bc3a786af19660a0c08d89291ab61c045f88959194e224c16088ad18f500de64f8913178601540108b330fee2afc26c80a91266074c14986bf1962248449b845116fe2e2407288ef0e3e0c7415f805d00320e043ac81ef03c2052459f842d004e312c3b589d110ae070c0188493034607ac6b18d2d1272350c3b98ca712b214fc01b880312261fdc49981d3052624dc49882070412142c20a893f17d217642a74037962e27bc3578283023624a46ad870117e207d40878cdc804f24dc15f81d3029207543c3827907ca18ca00ccd63193e244c5e180550042) (q (ReplayFast.packedGroup 6 0x25bc0d481a30b9224c45fb8019127223a449a852b007a11440af803b0b36124c2d8817f135e1a94540403b9266052429381a9126a06ac0a58d6308a202540e985c9144a34b449c803d189a2ccc482803b08a2241401e81d302920d1c128806d009a05b41f383e5008a15fa01dc03b07ca0f9c22889051a8624cc0f78a2518c20c840428451120a350c49981ab035207bc0cb8441089604ec4918c9d045a2b343b5865313a209b463a805e810b03ac15b808500c2232a042cc61168e31546348c95014e274402f890905e2327201dc1ef007a074c0a4803b1926063c0be8175157a0ebc09d80eb00c101360be817b02ea2a3c329401b921a006400d804d0eda0b2c15f87e707be14dc394404d8036244c010893303a60a4c498801902921fdc042893911d21ab444f804d015a14ac3f3853b0722324404c890b12ce204441584990a8e333c5a0897702d2089405880850032244c499801b009a1f9c04c8967004224e447481d302921ab444f8c91102220ac5a0816903b20aec1c880ad052624c43fb845b089e1134044893911d220442a388650d5a076c498852b113e068c290879101da000442082990446338c4238907013d0226044843c8163241400481d7027e000418f829915d208344df89071335027e24e89c88133244c499801b010a013400c89390d5a227c3f38c91015602b447487f703a60a4c4988451046618143f48a1f011324e43f38a31113e1c8429d88030e4e1a9c4df84ff0662157c3ab876e809b24e444f80190d5a23a448980211266074c1498931029217242938bf703461f9c5188c91009a24e4228823309ba1fa409c8175082a05cc57b851a810b006c48980211266074c149893100322ccc3fb8abf09b2021405780ad116233743f388030a760984483890b127223a4356889f09520b6c39f84cf137e022440884890a8d022649c8a31135212a43a0889f0d5a34b45e189331a86114407d81d71ac629dc44683c3134e151a042c01b122624cc0e98293126200640a4852717ee068c3f3804d12261fdc49981d3052624c40a48bf71272006447487e7003612a439e889f0d5a200c228890511460f7c2498537099e070c2a88a1f14ed01363c88966808b112c09d822d159a194a013c9d117b62f7c69a89f31a8e35744ca401b8032244c499802103a605243f380450036200c6b1880d004e1db416582cf04c202c40e1817b0e0d009e48989330042074c0a480450036358c5ad8b410032009c3f8888d0825011600c8913004224cc0a481d3052624c4295803d06de023c022876d13420b3c15f859b03861484483890b092e07fc49c853b0b4608f4356889f102225043fc882b19b2151c30d861d0dc612240c8812c808b244c499836f003200840e9829312620524295803d008a013449c88e90d5a227c408882b19b22d040b4827902de332c42b85210081013648980211266052400c853b01560dbc01e81d303fe1144302823319421fc43f4821b04f224e401d81691682146c63383770b62222c2604045922624cc1b78021007a00640e981490b92070c0b78939043609e4474889f192605a40be8175168220ac20e404182ea25c200dc019122624cc0a487e703a60a4c401801b0eda0b444d082cb059e02c41308c4f038613140f585370346010437e879118d501060078019122624cc0e98293126214ac49c88e90b62010200dc9131266200c02289130fee24cc0e98293126200643f3880300361fc449c86ad113e013429d826105b6241c48584cf137e033437e88110cc231ac2a3873f03f1013649c893303a6228a022cc9d00321f9c0e9829312621fdc01387f1008a02bc05688b10a76098466e8cb30ece241c485804d0dfa24e463586ad113e13fc1ae876f099e0142026c7f112260084499814910062f0c02a8b330fee2afc26c80a903a60a4c35f8cb1124224ec38f803d126200646a18451075a075c04a8a770f2a024c49c8d2d0d5a227c50f82db064a133c026874e80a30cc44df404d901226fa022c9131266052440181d3052624c400c852717ee068c02286fd0f2231aa022c021122624cc0a48527085606ac0d481a303a60a4c4988bf70b921fc440180190a5600f40af89390d5a227c02085b10926133c0e18a77143e197c4428732808324e444f80190d5a008401e89131266074c0a48cd9082605f40bd817516822a3c0b482750ca5009e48284508037244c49982e080331bfc48684710082013400c8913126e0afc49980210292006c49a81d3052624c4485838512720d4c01e81d50fee28942e4852717ee07bc0d181a9035610b421887910f0e306c1f28027017a18cc4728901043609bc39184db0ca60dc426a8803116e153c3728044809b244c49980ab015a25e2022c08b0619010600d804108e2244c4998935126e0d4c15f80451ac6156c0d48704808b244c4998935126e0afc0568045057a075c2284045922624cc0578cdd189a244c5e180211266074c1498b330fee2afc26c893716fe2e240728c5518c231a46968c9f11f6015405486bf1962231c38f831d0ed627445ef8b95003224e44108045196629ac5f8892d0d5e0a0c08d89291ab623fc69a8bdb1976329c557807a808b244c49981d3052600640674041803611c464f8935189a23ec4898bc300aa008459987f7157e136405489330b92079435f8cb1118e) (ReplayFast.packedGroup 6 0x5de6308c7902bd05ce04c817282e324b44c4817082eb27bc0b9cbf102e500c65ef803082ab3184072874502a905ce3808171822604ac08d816f922a0a0a0b6c71d131900c65358bf100610106630804082d325e405a4031927234b441080308047008c105857082c7244c06641618e3a263465d415b83d619e44bd414b85821c74638815b009a052a0afc96b09be02420aec31d01f1056e18e832a82ab16440a0414b97be04ea018c9ef006104ee4f7813a82932d1c0c38a6b0a7e27bc0898283023604ac38081f51976244c6388bc3072d0506090818714d62fc42c98c7918e232ec5ed89ed13e6044c141811b0dda04ba09fc2bf130104ee0898bf105061c04095811a814f32ec4698bf10e0200dc0898283023604ac09788cb014e2a7a046c08d0a12315c13f41378af227040174135929e223c4b241339aba1932097cd5d0c6d04b66ae85c08257356c31b412198ae23f2089cd630d5d043e38f88c2820714a44e640fb8dd2273207cc6e913a103d6364839481db31f41ca409181221b52062c091195100a6014892a813f0ad404f406d868201b202ec05d1279006e4d5801a804f11b4062400f804e24ba006c00f001903ae21d893c81cb158449d40e399621dd449d40b7816e038a051c37d08a20afc1bf81d681070afc4558103070625e405182e30105038e1288342810311444ae80810cfe0dac4c7872e81ab24dc4748bdc81a7350c69b8d471aba18444e340c788da1c12062c37d0161030e4b9802f148d02fe3b5891d189902c6126864281530e8c1d08628814f0ca45ed409f8a3e16c41df409999660c745354093898e2bc2044ccb30665021632c82c081071144041831280f71c94345406992f222aa02fc9310a1e19240d3405d92f2204a02ac91f0ce5013618e8958808b135c27440419236329a01dc8bd0b5a1ef201bc92d13e620846a1402f8af217ca013c64905fa189a004c009121a24f2010c51d0d7d006649b807706360be2004c6ff122624cc0e9800908e20a4a004c019122600840048027126a24e444f87e70a920e1447486ad1266074c0a486a10a8e0ddc6338b41192205cc345849912ee00bc49983830702089c42b85c902fa05d41d44027922624cc0e9802708e20a4a00dc3870712006a017c931003214ac0c889390d3222dc26984d70cfa17a2013c471004e244c49981490012074c1c0817f1995009e48980211266052400c893911d224c401e8009070a074c0b989af00d21a9448989330292006429580090702006c59f84930a49002623886ff121a002200dc0371265002649c80091022244c01089330292006c49a81d3052624c4485802706de0064474803d0fee200c0178933029224e4401881112160dbc01e81d30fee06a40d585210b361a4c114816f0422086c3db89af10d625dc24c89f9099200ec29d89bf120e0dc201dc18f031624cc01e81d30b9205d40be8061069e0d6c1e583b2805f07040e381eb0a76241c0cc87b7043600bc3b6859b162609f44188b4100822eea017c43508a100264898933003624d4013802106de074c0a481ff08a208cc205859b005e002448281d709ba112c3e2824902de00ec1f38277088e11240958125177605dc1d58361054900ee0bc8c92804f006449c88e9122600844998149003624d40e9829312621fdc401803b015a14ec0138811116e0114026876d059e0afc2cd8ccb092e07ac2c284cf0336212c36181570922306c4dd81911925013602689130fee24cc0e982931262006c49a8803007614ec0138045003222dc49c88110d3214ac02a84d71075015648989330346006449c88e9004200f40e98149192605a40ee8191168226ec2c5404d886a1142022c4c907321982013c913004224cc0a4801b100600ec05780190a76242c4838cdd015a24e447481d3052624c42958bc300aa2ccc3fb8abf09b2248405486bf196231344638d4308a2009c16782bf0b36332c64e8497026a048438f8b7f16822e24072876b008a358c444866d110208d42a18088808b24cc0f081ef100634b449c8935010a0fa41f383e50a860c8424684cf0a4626fc65988090e9d009e2288d43122624cc01d80af19ba00840a4801b126a14ec05580ad189a2f0c02a8b330fee2afc26c80a903a60a4c35f8cb118c22d1c4018019127223a469689310a562484463803d086a075c02e81a3012a000453b814b12de024c6b1804d00be0114010801b126a31846268451086a025462a8c69122624cc01d80ab00ba052c6b181d3015a075c5e1805516661fdc55f84d90526248405486bf1962231c5a3896f16fe00046a180af0032337449c8d2d126214ac5ca80cd193a1dac557807b194e25645f88701004e32ec4e28cb28113066c2464085926a24cc0a4817f1925017e180828f0aea03e2026c9131266074c149867d1261011619487b51196220c279403b922624cc0e98149003624d400c8939052624c45fb8527034600ec3c888b71022242c401804507d2055c483860101a2213c429863e808b244c499802103a6052400d8935007a006449c88e9052624c45fb8527034600ec3c888b71022242c4018c9302d206445a089bb0b3e124426486010cc2213c42988490ea22344418889d056500ee630801b189a008448989330292149c04a8bc300aa2ccc3fb8abf09b2074c149892101521afc65888c7168e)))) (q (q (ReplayFast.packedGroup 6 0x110c17040d19042337418e8cb318962d144988957172a002c5e186c50a3a1afc65888c70b222f7c49e8b330cea1d7404a876b01322fc40b88bdb197605b416085111262163c5ca8b450c82192440f86d718f5024e052867d0f22124411b80928113056464f831d121a24f415f8cb3189600245a2893112ae2e54005891317861b1449a8939113e1bd400781d31666062c66e8889112a22341be88670e0a34b45bf81a9012a06ac28e86bf1962231c3b5859101322f7c5f88089121a24f415f818b111a22544858913126a03440b040899a860334380867513e602241e283fd02c6177410d822f0c2a192409840899a86327c6598c4b126a33745a28c610e8a2a9c6388cbb17b62a7c069813301120a0c18b811b058204b46ab801d0dae31ea0b1c3c50502097467385dc82c324f415f8935113e24c400484db0aaa058c2488161030e02b400d4163926a227c37a8a830e4a19bc50041619262163c24888350261034644a890d127a0024485890712261bd40c5821b0d52034449880090b1e074c0ce8ccb03d62a0c2488835030e02ac0568855026105664868939122624d444f86f5001e062c3f386ad192205844858907126a24c437a8939113e1c8400787e70d5a3244474890d127a244c0e9818b0012222444a888d02a626bc39f84db02b2033409f82eb05e224220b0c1630b7e05443ad80cd127a0afc0e98183070205843854183927a114415f81610871058e4858907126a24c437a889f0e42139c3f386ad1922152437088e9121a24f428f891303a6062c0b186ad0fce23a4498851f113e1bd461088110b1e076c41589fb0b7a26bc27f80dd0f360a9c4b4866f0bfa190430b836c82c7033433a875d034606ac0b182eb05e200a20b1c9350fce0b8414a8385092623d406e84ff0f360a9c3e084790c7a12ec20d84b682c30bac178890882b3163c371866f08f904c60c48930822324d437589370d5a1f9c474893100861c94390891914ca23b414484ff0ede0a9c2288629123224c4320858901ba0df4116874880ff2f6c63d8160806f24d43f386ad00f5003e49c8935001215f445485ad001e17ac2d5807f006e243449e89350b5a062c22981a1127220dc125891c80ff24dc33d88e90d5a16c441e838f117a1ee201bc009001e17ac486893d0b5a242c48389350dea24e4454857d1262160c088851f137621ec0988939001e24c401b8009022221bc43a85eb1376160c49a85ad03a6243449e890b120e244c37a88a9031603340ac800f127224c44868037126a16b449e807f1239056645e84f50672060c0f5867505be1ce434e81cb0c9e059c1ea87690fca08d410b81ab0cad04c649b867b11d21f9c39085f701ba187c3418131046a11ac16f8183118a11441d8411f923a24d203fc5eb1376044443d83fc806f00242c185eb0b5a22143dc400f921a24d449c857d0316003c03f81c7121a244c0c588a903760ce2007c009126a24e4454800f06721bd4498851f033200ec486893d1216241c2be818b057e0df4382813f10ce068c53386e713b2066c22e8491106a149433286250962249414587cb034e120c2fa400f927224d40048931001e22f42d6890b121a244c0c5888d02b220446a1838518c224d43a28c4b17862d144988957172a002c36289b70dea147c0cc803b127a15f466e8cb3063a22ac4338d2d034615e4017852d084a2d1c0818aa717be25ac04c8bf10e0200dc0898283023604ac6a98d5512ea102458b8879104e0ac40b1811f06ad003e4868935127215f40c5800f00fe071c49c890d001e062c03f81bd126a16b448e41c798ce24da0dec90d1226062c49e81a108ae01c445282bf0d0e0f4c05681d30e5506ee49e81a108ae01c445282bf0d0e0f4c05681d30e5501fe49a86f5070a206c4668198801f16b449a8939001e247403f419b8dce058a03fc939126a1bd4498851f0332003c03f4199926a22a449b88e90fce1ab41ce4163892220d40e8407f9262002433e89350b56243449e85ad031622241e287b90bde01fc35486a30922317420a407f927a15f4272813e801f24e44088d4310322234442838512260024498851f121a242c48389350dea062c2d5867d0f3a16c462e867b0a22058c00787ff17322b6c24086d309a62072007c9310a56327c49a867b18962f0c5a28957172a002c362893d0b5a3374659886711560c7417082bf046611446968b7f0a3a1afc65888c70b222f7c007836b16d20c2416c82e301c21b4a007c5110cfa24f455f807f129e10943b5809917e21c0401b81130506046c0958b171012192427c800f0a6504ee5ef80990275065e0e981530f3219d44eb41958fce11620c8c9310cfa2ac20c7c8e90fce1ab425e4021978632c45bf8020831b19f427a418b88e2243449e402392d6008c04841898cfa11ca0c3c93102a6074c3cc867503461e420c2c5830bd61ee2035c935145201aa0c1c66f0db50346498858f117a19f4475880301a21a4428886090c810566375856d0cfa16ac26988610d8e056460b416582ce059441141818a7629d20bfcabf09b226720b0c2c102c1040e6308101020501162958045150105f6177802482f720a437d4137826e20a209ac135105105e61d28838810716dc3818690808b22e402240319a5a0cac0184013805a0a6c52180690106004c5f0410398c203ec08184df154d) (q (ReplayFast.packedGroup 6 0x24e42df8935113e054c3ad8b7f0a3a1afc65880cd1a86008c48589070dea086c35486ad0922207c6968a4518962d140058bc30d8a231c0018c9f127a0b1c49a889f0dea074c5998cdd063a2dfc07880510ed6013404c832b17e214bc3ac814317be1c040d5838113e60a54075811308860a0c08d812b12ea229c6528077065a0064093810906aa001c270871b007e24fa010c023189600245a2893112ae2e54005891317861b14486893d1272147c4858907001e074c599818b126a33740678d43019a19d4010875d118e068c04a8b7f1a5a034407d81f30a96063c51d8263193e23c43b5832b17be047c49c89311226243449e818b126a074c01180cf019a1d740d180d101f619d4324819f1476242c483889f1112223426d837d11e2192428781a30a3e1bd41e287a70f521e7c433839b0da21be44c8852504aa2b8c23a8532823f1ea402a88190df103ee0688d2d1226243449e818b001e002449c81d30046033c0668b7f0eba02545a2893112ae2e5401086751a862ccc07d890d127a24d444f86f51112225444684cb06fa24d41fe83c510ce185411785dc81f703bc0448c9e81df11fc6258b450016244c5e186c5118e243449a889f0dea062c66e876b01de2a74392822f06aa1f2c27585e30dae232c63d814a81df24d437a84910cbe1b0439d4089926a227c37a81d311d21f9c3af80d3167632443cd83850111034e49a889f0dea23a401b40d19a5a244c486893d0316003c00489351272074c01180cf019a2dfc3ae80950346312c5a2893112ae2e540058bc30d8a008446381c50cea350c28f890b120e2ccc66e86a90d5a1a8c64f876b01a224340c5891303a624d449c8023019e03343ae89310cea243449e837d112a2224351821b035606a40d1890b0dea24c4004816310ce132c3fe850f0c9228ec47887a90f3e1a5c36885250e7e1d0457184f90391034606881f30a9628ec13188f106562f7c02a40d1993e24d437a8b450922207c0018a4500a2026202ac7a3189624d466e8b45155e1b5c06882c102da01345f8870113e6044c141811b025604bc00e83c7153e03fc02a8abf0a79034663d86030fca090a03fca6b17e21c044f981130506046c095812f003a01fc54f409999ba01345f88701193e24f462582bf063a11441958bdf13e6044c141811b025604bc6528a9f179a0c6c02a8099157e03bc1894099955e14f2028cc4b02da0b0436b8c7a804724d449c889f001201442bd8099189600245a2893112ae2e54005891317861b140078b3309c6014454387eb1052236c65888c712722a94659890d127a24d444f818b19ba0c7406885bf02a61d6c6a18451023e34b41258b7f012a217436b8c7b05821c7407d8023027503464898bc300122d140078b3309c6014454387eb1052236c65889310b0624e42bd890d127a24d444f86f512ae2e540e9818b18963374068890d127a0afc02889351272227c498818b001222e440889bb10d211444c284db0fe2217c351813f03461d6c26b85cd0b9e0f2428840d1819a19d43ae81a301a215ec4448895111a0df42f28867080d03460698c9f11d21f9c35686830a0632440444099926e23a43f386ad0dc2024e49b89350dea0f7c63386130b7a0834442850681130b841758a7a80a300245a2893112ae2e540058913178624e428f890d126a227c37a800f1666062c66e8089126e19ec47487e70d5a1b842a48043101e24643e8876701ba135c106802f026e1b5c46d805102a61d6c6a18d2d01262dfc6598c9d18961b1465888c70b222f7c49e8451126a24dc35688e9148e25cc3b58a6b17e21c044f981130506046c095801d162e31ec14482c116d20552049c937126a1ab404c4051811224dc49a87e70dea24e444f8549101e32cc64e8c4b00122d144988957172a002c4898bc30d8a1ab428f88e90086037409b802f11b632c44638591001e1b8410684930ece1f5c3e889191216241c48681d3031633740498d4301a2243449e84510fae1f4448c8935126e1ab43f388e9113e1bd4498818b111a2324290822d00f60a2427f862900a21dba068cd2d17be0344052809881a324f4228893711d2327465986750eba070c04a822d0ed629ac5f8870113e6044c141811b025625d42048b17035a0a2431440998cfa1fb4257409380120112044ccb3189600245a2893112ae2e54005891317861b1448689351272227c0078b330316337418e8159193e02242df815302a21d6c6a18d2d16fe147435f8cb1118e16445ef80f10ed602645f8870113e6044c141811b025604bc00e8a9f17b632ec0b682c10dae31ea044c159193e243449e8913178624c400489390a3e24d444f86f512ae2e5400781d30316312c66e8b45011234b45bf851d0d7e32c40698c211022163c2aa812d127224d435186a9031624345bf8d2d0112056464f89130dea24c400781d30012308445c858f0b7a135c62e809301a104b62de84db108a212409680ab015a01a429081a30002064426b412d9262163c0c589350cea1d740d180d10c7e10dc41a87c90e4903c649e809512e601a452380a1157e253a069cd2d063a32cc0058bc30d8a231c2c88bdf127a11445bf82bf1666350c066875d038a02543b5809917e21c044f981130506046c095812f1aa600744538a9f17b632ec0b682c118f606cc55f80f101de078c0f883930a32) (ReplayFast.packedGroup 6 0x22f403e84d308021b1c037c2430f3a0d5402a4027821e29ac013406b91d6200c041404d832a24da024ccdd065625640134047815a1312021cbdf193a1b2c49b88e918f205046388cc70512029a01fc939000e002445e86ff0182206428f85ad126e19f42958a350b8e19a2010cc9d126e05b403f8021014d00ae052802d064d009e5ef8174804b0e140608938803302cc3794007927a0df40018007127a009a003c007127a11b4001800900320afc2d08025127a11b400c82bf0b42000c00486ff0056010c01f816507aa27dc116403f800e0064004893d08da0afc2d089310b5a1bfc075800300860294236803d07c207540f183750f321a140f881a9035613541eb85b5020e0854329402b800e006449e846d00060d4c066813f0146096401981d316960bb4484402583a600f41f0815300de2dcc37f80250086033405182590ec900960a983e1007a074c1a9846d014a25b407e81a9035616d40244019927a11b40048153003206843c681cd038214ec0f5880309a6003c37f88bd112a283200cc01902a6074c49b893d08da002437f88bd004a23243cc896d0382098429d81eb112a00fa012c00307c200f44ad8b4102a624dc49c88e908da06a40d583d7004a086c44688811049006649e846d001200640d085a1059e0b4459281c103d6079c40186ff0b5a22f461d853b03a61caa00cc9390afa24dc474893d001224c422886ff120e16b445e803b114224f423681d302a606140158799038225b429d801903d600fe3e38c3a805724e40d1843f1566124435584230c26118c439886d0fb61b42010c207101d006e03c8936800f1bd40018007127a009a003c153009a24dc49e846d000e06843c680ad00362292003c02100060f840a9803d16e6074c037804d126e0d4c49e846d126200ac1be80cf117a001c06684cb00c223642cc87990cea143c3248047034606a40cf8455091e0b542da828701ee036c59a402b8042000c0a981d300de0f8401e804d126e0d4c49e846d057e00fc1c3838900362cfc383842d00561fec16a8650807f013449b893d0042054c15f800307c200f45b9895b03a601bc2368009007e013449b893d0042054c15f800908da000c1f0803d16e6074c0ea8043014a078c1ba896d03e206a40d583d7023a02f4054403f819a22ac051837f158206a40d582590e0e053c04d88bd024a135401583fb025202040fb4021809a24dc01f893d08da115c15f8071004100fe49e800308da00fc1be80b0807f0024498804d126e01ac066893d06fa22f401d85ad1272000c42c846d1156028c01f886706fe06ac0b382590e0e135449c88a903a6053c33a866b0bc217141bc82b108462bba035c04d126e24f41be89391152000c42c846d117e204405182e110ce1c1c272883109aa1c3c39a404d800601dc03589390d5a23a42be88a90b562094026867b0b6101de01e83e112b62d044468c6680d701ac49c857d11d21ab44548825126214ac2d585b080d7000c1f0803d12b62d044468c6680d3327449b8a6b0e5a26e4407405f895605b202ac81d11b1014607680f501922a1c25c404d927a0df44b040439262010c47588030c121a42021c8bd126219f43c884d3028e2444582403f8346182c49e82bf018d00de5a281b3094e152c4be402382fe2a1c4af40039272000c0118003121a24f40d08913031601c401b818b0006244c4868071127a115c15f8021034224e449a86f5184216ec056805c806f033423484c4804724d449b87e70dc21ab4474890d127a0684489889f0dea062c0048469004602ac0568857176225e40d282d31682024c0214023927a068449a89370d5a1f9c47481d30ad6227c37a872b163e056c0a8859d070a200c1ef8037099a1fb2010c93d03421e340568686803302ac056826112321a1a007c8030571000e0e98939126a24c437a889f120e242c0118021126a062c49c800f1226243449e8023019e350c6258009168a24c44ab8b9500162f0c3628b3309c6006435b882911b632c4463889f19ba000c5528a870af6257c4b9885d000e2dfc63d82c10e3a02440ae8d2d17be27bc0898283023604ac3808bf1009a05b40628c9f062e23a43568683143e0b840be894a804324dc0c988e90fce1ab4390818f0ebe1af464884e7128201ac0c087ad01ae15ec2c180b90b4e0b7c337805b0c321a3c2b34007927a24c40cb80cf0199000e004818b121a008c0078021029a054449c85bf126a227c0a9875b000634b401f89351272008c00181f304c600244898bc303162434007802102a216fc44f81530eb62dfc0668d431216241c0e986a31a5a001a01fc1f304c624c4324850f127a2dfc48980cd1a862f0c28f890b120e1bd40e9800703be06c4000881918621d64411870909b6225c11a87a90f4a07ac46286390272175c1d489a70a9d00665a286d6800f24d40c78c9f0a9607cc6258b451262255c5ca800b0d8a147435f8cb1118e24f428f8b3319ba03c43b5832b17be001c4788054800f017c0d18c5d00d202840a2400392262f0c0048b45121a003c01089390b7e24d444f81530eb62dfc28e86bf196203346a180231262255c5ca81d31666000c69680070006244c4868021127216fc49a889f02a61d6c06680890045001e64f80ef12e600bc523400380122d144988957172a244c5e1818b121a003c010814d02a2))) (q (ReplayFast.packedGroup 6 0x31343b584d3117a350c447894511de2abc3ff89e51216241c3af87b511d211a4696805f03d6155c016884b004222f449e81d30ad6134c0d0846900be07ac1c5838513d6206c03c87b10f3a05340d28b1916822dec233849080430304384889716662dfc010816d009235544ba8b17105a17ec1f94041803a002449e81d31262062c2b58007126e24e401581fd102222e43ff89e51216241c001803d0ebe23a40d084d30d9a00c43ad870908d2017c0f58557071629a442588010922167c3558b410dba06fc5a940318b7e16dc26b81c10f3a144c4a8402b80122d1449e8007003a24e40138abf00822ccc0d9890b120e062c6968bc3111e253c4a28135164632c4477893108ae32cc49b88e903422e5c64e8cdd117a200c26980690012134c4018007117a2794485890703162f0c49e801d1272009c55f888f129e25145a28135164632c4477893108ae32cc49b88e90342327466e8699008631343b5802b003a002449e8939004e24dc34c881109a6200c45e818b11d224c40d085bf0b7a16dc43f81c101ba1e740f5884b1632055c12282371866214a015c75b008a22bc51a85a500560e2c219879d00622c64346808710a22dec20881b510a6124461784610e8e195425140699a8611a40348803000e27944858907031634b45e18abf111e0074004894f128a2d1409a8b23196223bc49b893911d224f449881a1193a16fc2de85b7111621fc2dd81c1167e037429d81eb034a2abc1308b1916fe2d0401087e7101220940908c4d0f021e5c0b68cc9009101a602a8c4d0ed6043c5ef805f03d6155c015843314d62fc438089f3022605bc08d812b119606e45bf807e80bf07040a6875880ab200c45e89370fce19ec48e80651032206c48c8c08808b07ac0ad81c101562ec42344043926e1a6445e807c8083002449e8007003a24e4013893711d224c4085857d114200fe0c5893d034211a42d689e508ae24dc45e880309a6196c012891905a201e45d881c103d6155c016884b0f62119c55c4027926202940c5827a80432e5c01b8931168a02140db401d927224dc00e81d3000600f428f80208047145c3ff867d0a3e090c3ce866915020d5410680548043145c3ff867d0ebe134c146840100dd00760c5801c803f16fc66184d6803b002449c89370a5619f4474803f1666255c5e1893d168a200c2698027003a2afc4a781b30082007c5a28abf036604d44a78aaf00a1007e658801f12e60254234802b004202ac29d80ad10ae2ec45de809700862abc43f84d70046150c4d88b94804324f404a846900122d145998abf0366253c5e184c500e62dfc022401f800e00fc49c80090a3e24dc29582b50082242c4838b45003a2afc4a7817b004e350c2698803117a19f44748003007a074c5e184ef11de007c055853b015a2ef414780971012010c2df85bd1116135c01080dd0d4a284c5ca89af0c6a2a32010c0ad0a76200c5998c9d126e24f42df85bd111621fc26b80dd000215a435286bb047a2abc2908857103e3134091876b1a5a28dc19284b900be012200fc007127a24e400489370082242c4838233003a114426988bd0cfa23a40e98021172a0684234852f0b76131458f81af115e28d41c5862f05a218ac03c830b0c5a18d412b8385003e18943848c230fae1f2c41787c30969008649b803f12720024003851f004e34b4295890b120e00746a1867d19662ccc4ab8c9d178602045e18009168a007455f894f02f613bc4778007007e24e428f89370a560ad4020802700060abc6a184d3100619f465988e91666255c64e8cdd0b7a222c43f84d701ba15a435286bb16fe212c5578d2d146e00dc40f80bb05820234010812102be01a4053810f0a61020651a843316fe2d1455f894f02f613bc477859119ba2f7c0d98081117a06c440c8a71017e313403f40818f3a025c40489ef155e044c01b816f0582046c090812b0f2e2e42022c8dd02f100ae015800e8087022c49e89790466114426988bd0cfa22bc1c58b7b02722cd424883a715ee1aac14f851b165206a40a689708083002401f801d126e24e42698803117a14ac15a867d11d224f4079892700820254016888b10fe135c2dd86a50a761c42020c009168a007455f894f02f604d401f8b330366001c49c8aaf00a22f0c65880e5126e14ac15a892701e6009c6a184d3100622f433e8cb30a3e23a4001803d03a6327466e8795021e00b42df85bd1116135c06e86a5109626bc40f85f90bbe160c05d855108fe1f2c5bf850918c234b4021402d98762834015c7d7195d00760048937127214ac15a851f11d2074c4ab8bc3127a2d142b58b9500162dfc28e86bf003a0294228800909a6200c45e89370a5619f40e98003005a0dac2a289790056000400b82cf049208c43ce8669165e135c3aa8b69043628642c18a350116140411f8559184a1efc34d401d996213bc061893d007e074c2b58009168a001c49b8939004e000c5bf851d0d7e242c4838957172a002c6a18b3317861b5c696801c804f1a64022402192ae2d1464e8c71155e023200eccb111de32cc64e893719ba31843ca810f17be00841608c7b16b20324543801d0866009a010cc9d19621e5449b8041014e081c0f9880f0042055462640279642009a03ec5ed0cf6135a03cc59d08d2054459f402799ba26dc365802680ef145c3ff867d022a) (q (ReplayFast.packedGroup 6 0x24ca000c001000611bc486893c8007244c0008bd70596000c04789350dea0d8c0578939000a068c0d081a90356292459c816b07be24dc1a4834b092623a43568a310a4208a40068931009a1af4323879f0f42069a002c00317ae0004047893512720b2c37a836303a602bc65e852f02a207ac1198451065e003c24a800500062f5c000808f059608cc1b181d3015e004c0048212800b24c400587cd000a00045eb82cb000624e404789350dea002c3e6832f113e001c24a8bd70006000404780af03a60d140508075028a2a043e6802906a1001e49b86ad000d00161888307000a012c1a287df0faa16e42668a8100520d42007c90d02d1003649c893711d224d4228822b0622032c002821d102e087c3028449027a111a003c00700f5002e1c288170169002649a8937121a24e4474875f031e250412b801105ae0e140694005926e24e444f86ad051201ea001c913002a00041658939001624d444f80271262074c0048001015e000c2df8675002a13dc007800500b628cc2bd845b002e160c2de88bd1222134c08a84d70b62177c20b845e800b005400080af0006002c01385bf126a24c445e800f03a619d437f800d000a13dc2288017822a08d402940058002002c49a80af0dfe000c013893103a616fc33a88bd0fbe0012006c93109961ff43248a3b033e1ea42e9872e801724e400080af0012000c2dd8015035606a41288c5b022a009c49881d30b7e19d448884d70842105c00f800d09a617fc403801d0dfe03cc45e8a4f00da00f427b85ad0016002410385830bbe0f3c2fc84db1836324a005c5510016013c3b08be90072027408b805700b20462005c2d70f9e095c06a4003802a000416588bd002a000c49a82a31272002c49b8003126a1f9c0158001001222f433d86ad11d2006400488bd0dfe00ac0058937000624d43f386ad11d2006c00a80211462005c44f81a3121a009c088838b09a20f7a00dc4d310061fb4506401994e21f543ec8a910ec5005e49b87e713ae006a005c939001600ac01081a3000624d400080271262005445e89d70ffa0d343ef87d914760b343d489390d2e289c540400b996600245a280271262255c5ca800b1786000c62586c518c224d43a289b7002a00845bf851d0aee32c45a3802f084a2a9c4b5831d01f2291c0008345005606ac0d480af0dfe243445e81d30a3e227c00b833712aa17b43e687d50fbe350c6248c3b08a20b8469680230292327c17282f10d5a1b640318c91004a006200bc001068a02bc37f8009117a074c5088ae1100e03cc08a8c3b002e1f3c3ce8417192100ae01389310cf9008e07f83c68043000c49a8001015e243400a88bd0f3201942284003800202bc37f890d004e24c445e80210f322c7c0118385112e24e40e9803d00020d1c05786ff001219f40018a7b090a22f43ea87df12161f343ec8c3b06ce17fc24a8937117a226447480d5108620cc540882f09a21d8c31185e1080625a2011c0010169000e01e8015001222f40e98001015e008c00180b68047134c0114021800202bc37f8015001222f40e981a9035609442ff8c5b100e19f426980f3141a013c55a8020804f005400488bd000202bc13d81a10b76056c37f88030fbe30ea011c803002e0824506401d883e09cc26b401789a619f445e8a0d156a008449f4015921a24f2009c015167100460d085f0801f068c32e8cbc800f24dc27f87b30f1d0016269880309f6245a000c90d122600040028931031601c449e81a100ba11a4023400383560282000c18b000624f400980070012001449c851f0022033449e82bf0b1e22e429d867d007a074c1a984d31222025c00788eb0bbe135c08685bf09da00045dd885708a2019a003c009000624f400289390a3e004401e81d30b2e001c0a28b9900ee2c2c011800103160072003c18b0006005c002801303a60d4c01e8061127e166449e80071272147c008867d03a6000c1a988bd1222009c33e891109a6200c37f80030b7e16f426b85bb003e16c41278ac505420a74228830901162864511854f17d21f5c509402794862ec40e18493049e16c4538883b0069005e0098003000a2dfc0e98353007a018449f8597178600245a28aaf026e2ccc01786d7127a001c49c851f00222afc0288cb10cfa255c07980e30dfe200c4888d2d00d6350c00b867d154a232c5f486490a161f4c29940178042062c630831d1966074c5998bc3127a33742df85bb0e5602545ca8101020600dc5ef82c1002d008626988bd0cfa312450688350a161f4c261401793de05dc0b94011807a074c05280e70b3224fc379810501c203a40008011002e1e74473401d8cfa000c0e9803d004216640d181a90a42275c349801c804b037c06c402183a600f42cc84c4803b000c01981450ffe145c33e81d305ba24fc2cb84d50c1a153c04f8be88027062c001893d000a001c0048939021603340e9803d003a147c009867d114216b451a83391222171c40c8668803b19f42be85ad01e61bfc45e803b031a28d424880250b8a16a44338622800b24f400e8021172e2f0c0048b45004e2afc4a780050012001c00e8931127a24e4013893711d2042c2be88a1007d001659981b3000a2dfc5234021978600740048b45127a074c498818b0ad62afc09a894f164632c464e8007034224e40208453005624dc146803100aa) (ReplayFast.packedGroup 0 0x24bc49580011226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000080009000000000000090008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000080009000000000000090008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000080009000000000000090008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 100, 103, 156, 159, 175, 207, 219, 235, 251] 0x800080008008000000080009000000000000090008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
