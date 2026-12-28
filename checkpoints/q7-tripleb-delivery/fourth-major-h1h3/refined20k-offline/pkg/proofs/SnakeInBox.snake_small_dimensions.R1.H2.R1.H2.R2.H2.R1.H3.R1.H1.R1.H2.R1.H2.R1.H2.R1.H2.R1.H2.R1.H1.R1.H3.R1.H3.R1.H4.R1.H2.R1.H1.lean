import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6b056)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1161bf)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f470881)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456891) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x10a177) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1be35c4f897)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc53897)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11718d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10a169) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x11518f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec4f89b)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2cc53897)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x73066)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x115195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a23346284d)) (.fork (leaf 0xea1cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x106151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842e859) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1762b45582b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14227c4e89b)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a819) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a631461883)) (.fork (leaf 0xd618c2582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x104177) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1181dd)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d4568a5)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc59897)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x72064)) (.fork (leaf 0x17a2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x118a2f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1161ef)) (.fork (leaf 0x14227c4e899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x10c177) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1101a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc5582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1161b1) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1141dd)) (.fork (leaf 0x11718f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f636c5d89b)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7506a)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544a855)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21e42c855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f879) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec4e89b)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x10815f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1622b45288d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfe2368bbf08dd0d9e5a4823106cd0dee0b984ff04090de64aa8c2112a50d7e599888b06bd0dde16a8b3c86cf152429d42d185a22cf21b2c8ab10e50d8e4cf818a82af055c37c8b42814f029c59d42db85b62cf21b0c53716910d7e59989ed0cb61a1a1aec43b09ad0d6e1b6836903110d665a1846908e201ec24d818c864f0dc4193435783821f2c37586e486ab05cc2464353967a0b9411c82d686a31c1c3c5434f84560b6a1a5c2db176a0b521a4c83d06890d1e4ab8c1d12b50d164b3896103310cde3458b328667113c197c5630a650cb62b38b3a86572d1456d88eb14fa2992194c68f16650c9e1b7818886472cec2b18321814a0a3a18fc795180a1e3a18bc44f168a110c22f8b4315b20c5a18ec115022e063218bc8db14ea291a18acb330842023c07243078e0e2cec2b18b4486030fb41f5818885d30f241e7818c859b3f7c7f742198432395a165c2191ca90b1610c8e528583086472842bd8432393a0efc1df1ad50aee0ef8d688533077c6b3428d83be3592145c1df1ac507960f28d5c851307946ad428783ca3562142c1e51aad0a0e0f28d5483d307a469f427f83d234f2134c1e91a7509860f48d3884bf07a469b425d801634ba12dc20119ad09661008cd484af0804669425584023342129c107196907ee0fd8ca484a307ec65141fd83fa325a108c1fd1929079e643821103ce31e2127c21118e9090e1a288df168509061b584da847713f42848b45046f1c043c942358f321bc43a9421f8d861b145aa421d9686236453a8a488437236453a89088433392c0008e4c842f023c0424203839a1d52018c3a100620ea20ffcb370ea62f7c3a841f9995a32bc04ec61f013a2cfa0f9c635168107a669981c11a6907966a88d5302f31c3c59d81791689078e6a08b931a8507866b68d6f0343068459b872e83bf357c0e38d60819b19740668b3c81fb347c68e8cf1171633ca079cd0701e63422005c00b1a32341c684810b001607ac1008d1901fa331c66b8ce9001608040838d1901fa346c67f8d0119e233cc6728cd5042e3312085ccdb1712337207ecd091a0e32f45bf8cbe8017086407e820119b207ac66581ff197607ec655810b03c2078c0f281e903be002c7f68feb1875002e0058c4883bf077c62b41e983e631820f2c1e918dd078e0f28c7e83c30784647410b83f2327207ec20103d6041c0fd81fd19da33bc66d8cdd19ae331c6648cbd197e32dc6528c9701fa079c0f18c7718f231cc633810b18c903f66438c81190603f41014219840207ac0838d031a0a33c4679821319d2335c6648217996a32b45bc8cae842733cc6788cdb170a3372108c21118c606bc632421183c6319a101c69b1669080666681c5199d07ae08381ff1971041e100820303d6079c0f18c891916320c63b8c7918e6319c0838c64840707f464c420183f6329a0ffc1ff03fa07e464d41ff83f632a20fecc910006324a0fdcc9f037632820fcc1e103d632320f0c1e503c231f20f2c1e903ca31b20f4c1f303d2317a0f9c1f303f23fac7f48c3883f3002c62341f383be31520f5c1e103ce31ea0f0c1e503c231aa0f2c1e903ca31720f4c1e903d63fa47f38c3683d7002c62241e983be314a0f3c1e103c631a20f0c1e503c2316a0f2c1e503ce3f9c7f28c3483cf002c62141e583be31420f1c1e118b2078c0f28fe31fc230c20f2c00b187d078e0ef8c4c83c307840f18fe51fc630ca0f1c00b1881078662781df965e312a005cb2b187900260048bdd001507760048bdb0015076e0048bd90015072e0048bd7001507260048bcb0015001e0048bb9001500160028b65000d071e0028b63000d07160028b61000d000e0028b5f000d00060008b5d000507060008b5b000506ee0008b59000506be0008b57000506665988b2d16a106365978b2b169d062e5968b31169906265958b2f1695061e0058b29001106160058b270011060e0058b25001106060058b1f001105fe58b800a82fb2af4005417b9576002a0bbc907000d05d6482800682d32404003416591fa001a0afc8f9000d057647b800682b71c8c00341598e2a001a0a2c6e1000504f631f8006827718e400341398c22000a09bc60f000d04d63068006825b182c00341298c0e001a08fc5ff000d043e2fe8006821716c400141078b5e000a081c0070b5a001207fc0070b56001207bc0070b52001207ac0070b4e001206fc0070b4a001205cc0070b46001205bc0030b42000205ac0030b3a0002059c0030b360002058c0030b320002057c57b001102b628b8008815710dc00440a986ca0012050c363000902361b0800481170d74002408986b60012041c35900090206195800080ff0634002407d8312001203dc187000901e60c2800480eb060c002407382fe0012038c17b000901be09b800080db04d4000406b81720012034c0b70009019e05a800480cb02cc002406381620012030c0af0009017e056800480ab02ac002405381520012026c075000900ce0398004806301bc002402f80d60012016c069000900ae0198000805300bc000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cf22c6ca43168504360868b348a6b14d45a4458b85ae2cf216cc2d9167916263558b348b071abc59a457b8d4a2cd22bcc6ad166915de43c8b3c8aeb1aa459a456590e62cf2134c86f167907f60048594821709a40858d271a52347c68e80fd0aca042c69380fd1a3a347c69486bb166a34246868cf703fa336c0668cdc8acb2ccc08e8b351a0e343467b81fd04af336c3368cdc8217159412b8d091a0e042c12b8d070aee15942ba81fd19f2337c12a852503c20944108852f049e31c45b58c728aef095c6838565166633cc67b857503f9042e6788cf7021607f22baccdb018633722b9c22b0ae30c3416e44519dfe1144780456f967a21c4606887483a3074459b437386e60dd40c4437b9b461e846d2404d888e0622016c04d005a0dea088c111166915b60d7890f0bd616ea11bc799046d15ae18f850b0f3a0662297c52f1909095e12b8d10873b0e747d94567873a3ec22b2c2571a2507860f08cb08a4b1494660449f853e0a740c6833d093e0ea22afc275172a09e22adcebb07a23af22abceff13863c022a9c3a101120e8a2a8c7a5044e06642a7c0050319152e71881e51c5d14e67018de71bbd14de75d89691d7914c659980e51702038a280c8ab10dd1346334886e865f220c4384311954e14045a2425d82e61252129c3a916d20e92126c34107fd092e27f821389b22f0c268420196860d042aa846883f30cbc5a441eb96860d042a3846883d32cf40cf82e305b107964578b3d06222cea0f1cb3d05d60b4a0efc24d049606220abc19f05a5055620989c3167d041e5a1844309c211a2079c1af0b7503c60aa8157166d033e61389de8017078c29881df03ca07ec6a781e904a607e4005810703d608046978d1d1a62336c10980f119ba336c68f8d1d195a32bc0678675166503c665a8cc901e6337466d8d1f1a3a32f465f80f10d262cd2079ccd7198a33546758cff01e634520fcc1f919ca097407e8cfa84a7097407e825319fe345c0058d308a6306946bc41e39b1a362c2988d7b03c635f2298c1fb1a960a2415d827f834a35da0fdc27f0a62095c68b81fb04a63402298cd2d04ae34446838d091a56347c5c68d1c84af07ec67e8cfb042607f60f38ce083f7079c0fc8ce683cf095c298853703f607f429781e68a6f078465945318a4a330a297cc810be2320a295ce3d000e38fa279ce77000a39e2278ce8512323a1a22fcf2d08be3caa262c4f1098a2d0c7c68a9b1f1d13c659b8f8d09e63e3a262cf8d08f63e3a1cec39d1f5e13147d6439d96860e747d784f11f590e761ce8b4884b73f3c0ee8fd084b33f5c0048fd884a707e4675825b0a4a07ac66341f984b207e40f0825283f3149466241e1995a07e4599809b195d06966b681a51ada078459e87351add069659b8d6f034a2d1a293cb411cd223d4735428f851e2cea292ccbd014e32fa291cd1d1a3e1b5c36881988a43066428fc1c50319146e222833908e514662e487548a2f1c043c84515968605d40b28a468a2705e4053828e8a231e3c28581370331143e284883f071108a61148b528a171e2c0ac878e8a132104422834489f70f841eb818c89eb13cc0184297852e2cea120cb4709fa0902278c54b09cb13145a144cd8a722d22265cb350cd2132645586a4898f1d3c59b41a183421cd459e44c5959e153c5a444c3966a1aa424884bf8d6a066224fc29b053a0a840c683d3093e2d4a117c22d045e062225dc4df09ce2d4a25ccb4709d6066c26944b78d1a2cca25acb7b04ed128e14e814d04f112860b8828e893f137c1ea83a8893708bc04244999686138c2228468892f126c24e818c818b031406381888927117422d818889232cd4354813b0d49123e17483a2891729145a14293853a0a52039c28f052601cc244c29f0319121e445888f16661084242c09901c9120e36986d516a9120653b8a7314e229d40cc86cd0d9e2d5223fcf7314f23dd223ec27316ea09da23dc4e5168d11e60a7837e88eb2d1c26c8bc509a50d2e59e831303260d2a1b1c9a106c50f9e2c083e711162cf2237c5830b022cf432d888b0e5622bc43944679222062a232c7070315110659e888b08810e767d68faf073a2b4459f445f941e2d02228c9d3139a0662220cb3d0e5619344558394887f36a46df44379be60a8c6fa4435967a1cac43c4433968e113c27e841c86cf110c1b3443191e62a941bc442f968e113c27f841c885b2cdc3cc87290dce1d421f4c9ed07d10b4e1698b3c88532cdc3b487770e9d08ee283823a883b13445a344119f3a072c7cf440b97620b4a1c5cf731eea2a0454181988227044c59a41f391160e2a053c0a703e62cd2204ced71dd1101679b81c91e710f967dc83e487f32f2429d43ef888614d21f4c65b15fa24344ef43e78b02160c59e864d0e560d921ccc3991f850f961cc8fc087730ee459f43e394e629c45aa43c78c9e1a221abc7290e0e0d5a1e2ca6916890efe1df86aa87872cdc3af87710e9d0b5659e82d5175a0b421dfcbe50d590ef62a682310a710eee3e286e48773100c5df840487671e6c3cf8b54875b3dcc24f8f74873b3eb42ab8fae873725745f4895a87333ef40ed8fbe87272cd42f68392872b21cc60a887887272cd4455864d0d490e4659e824505a10e3e50989de87172cf444c823905a50e264b1896516a90e1e59b874d18121d2a1c1c8ed12a5) (ReplayFast.packedGroup 6 0x1a3e4f089eb07c51a365168a2f03151a2e0d68197166e220c0d085768d130624117813e8d0f29d453b8198813b02745994681966e082c02181d2888b134c5d184da809b1114026448596660bd42424675866a0cc2339cb490a9a08fc2664663967e153404883fe877b0ef45a4465f8492091c0c4465d807a1912325c16d0b611926103820b0319191e04c83fe8c8b0d0427783a08c870c2c175819305b9190659b80430416169a31fc03b036216aa31eca33146a062a211c9e908462cfa076cb3301da2ddc073460589c20dac26b45fd9ea63da2160cf471e460b022fdcf031e2517e676f8ef48bef3b7c77845d19d7e3b422a8ce971d5514ae74b8eb089e714ac279454b9bf2383a297cdf91c290cbe1978de28a4f37346f145219b9a37a2145c28b1b7d06960d28d9a89e336046cd44c5834a365215ecd811b290a16128854b1d81094612885271d5909462628251050a0af473044c589e23a62128c4c504a217f471344c5882217ec708441187c217e46fd43e1865e17dc6f2432f865e17446e7432f851614bc6e0428b85060a2c6d54283834a0a0c6cb42178376004c1808216834b097c0d28d82836706b459e819703660cbc59b4035801e00340d7805906b600d21ebc3e112de25dc1eb852087771e8c1118550859b1cdc51781c10e0e1bbc1dd41e783ce1812108c1e71a1a08442628d2484bf079c12f82cd1a1d0e76208839c8c03104430045ff8bfe180231dcf711f0118e67b78f808c6f3dc47bf46359ede3dfa319cf4d1ebd18c67a68f5c8c5b3c6c165462b9dfa3c3a313cefb1e1d189677e8f0c8c473bec78646219dae3baa30fceb71d95185e75c8eca8c273ae4766461185323a8a10cce1b0431183e70e82188c1b37bc702460b9be2381a304cdc71bb1002e0058db68c0f002c6da46059a1a097a0f3c60503ce338a302ccdf19f109667e3825885773f1412c42899f8e3f2a13fcfc51f95042e0858d9e849f042c6ce400b8216002c6d041fb849e3612085c60504fe0aec144810b03f63532302c24f1b11180e1278d8684b33f2412c43999f760e621cecfab073918067d4839c8acf3e9c2b344119f1610422ffcf89082114967c3852488bf3e1429242cb9e520b2a162cf2705891016792840508be3cc2202c4051e79152e754852789e23a5214cce6705310a36732828c850f398c14344f39cbe0a12278c2bd09e213cc72e85271cd913ce2798e7a89e313c474442199c5a0862130ce2b04c1095671482548a57389412842bd8bfa0af42958e230a9638ca295c52b1c8117f670685fb9bee17e66f085f79b9617466de852f9b4e0a2e6c98283834a35fa12fcd230421069626281a505160a0c6a28d2104bd06960d28d70898b342c166ccdf19e9078663981e084b731c40f04259859a096412d8fd484b309647ee42cd859a131412d8fd2898b09647ed441188223e6c2628f92882310447d145258a4a3e642628f908a4b10447d042cb8596117c79a42cb880a3d02162c2c508be3cca162c4051e7d0b06160845f1e5d0b062028f3a85330a6416085271ce90b062798e82853313c4748428d851a0a642938e72853313cc740428d89e23a3a143c287051a149c738428d89e639fa143c4f11d190a1614282870a4e39ba143c4f31cf90a162788e8a84330864142854b1c750a162958e4884c30b2c130854b1c7109862958e4684ab0b1412a854b1c6d09562958e4484a30b04128854b1c6909462958e42849f093c14c810b1a920a1a127c1a51ae90846108828d050a09846a34211834a35ca0f0c2550a4a07841288211049e14ba22ac5d1008e2cca224c455168a11245188b428beb3e541888f968be73c8478f85f31e3e108c79045f393d22cfa28cca17168101ce0398b3a893706ec052849a827f07040d4816d027d145e3cc851689a32cf445584d0896b2cdc3ce8518810b06ec05e80a50109120e14e814d096a128a23ccb43093a11e2149cb3b02ce0a4a240ca7114e6120c2404235846a2cda2f7c30d1675177e59e82e5069d086e002821a86670ccc5a445db8f46088c68f8d1d0d821aec2a8812b1665084e1098b4685af2ccc3448bed0651075659e82d317420b5a0e9cb3703a62e3c0ea437f86fe2d0a1abca3906ad0e561ca8b3c8177071405d453b8a762d22299c533169114f629e8b48891b12345a24007800e232a2ecc755166d0ffe1ff8b3e8397072c56045d7948e2d0a2eaca651689174e5368b448b97299c5a241db83b62bda2dec005121116ee5318b448b1f29ac5a241dd83ba163a074c0e9166516e63438b328b6f1a2459945b590e22cf22d9c1c50c910cc6000833088d311a45a145b1838204fa1fec3fd167d10062008b3e8807100c59f4407880e2cfa21cc1c9087116be0e387268b5b06ec04240e381c62cca076c0ed166503960728b3281cf039c59940eb81d62cca2d5c1af006911c62388b4288db11b45a1446b88d62d0a24ac4951689063e0e3818e8a3b072c28e41d983b22cda2d4c1d3166d01de00180768b4f075459b41d783ae2cda26cc4d9168d134e2698b4689af135c5a344d589aa2d1a2d2c1c10dc90a461488b3a864b001c1924295852a2cea26dc4db168d168e5248b428b43292c5a1459f8ea22cda2cec74b166d166e3a98b368b331d3459b4597949a2d0a2cac1dd1621164e5648b488013002458d459190ee))) (q (q (ReplayFast.packedGroup 6 0x20f63ff8f5890772cdc0cd81d09073221c54a8594906f2eec20148358a0e1812252c4a514f22d12419c6710cde062a34bcb3f080e2ddc20045cb90662d0a04ecb450ba630142e5409b813602720e8cb3709d6074224fc6970082127a0e4c1c916a520ce2eb8bff0b2d074602281d0891f0dac247483182860a7423e482f80a20632416ca09086120ae59d829516fa0a42414c14705ea09c235fc4210d7d209e0a58468904b2ccc020842101d5208e21088189043068426b481f85fa09c240ec72b06c9206e395859a86bf2ccc2e7835e8e3b196c334871d166516a644188890b51030e061866d1669089e7538ec31d8a14dc74985508447368c6d28223044e063225fc6b3097d20661a084e1074101d60e880750b51205e48689ed13bd2056138807904e9204e19d83a8823717b42ba41198232046c5a9481181520632407cb3709c22d0c37b8a9b0b31203645586ae90172a6c1b584d487df2d242a383ee90132d0c2708200900f2d24404845d100e124a404cb490a9a14ec29e823d0601201e1808672900b03f412f875b1a0d200e33287330bd21a723e1c1e505291eae1cf8bc3074d1c7e2a683fe86cb19a41b246f9838e0662316cb3d0cb62bf42b7425b8c5a096c38f462d9686096c7b6863b0f861be2308c64d0aed180e12d86f88be717cc31642c18f5617cc16044058be610122fac5f50c0513ce38584f2850f1c2c143428d8e160a32127c70b0c2107ee2fa824e83c317d40fd41a583c217d40d2410b8bea042a128c5f50e160784128432f8bea078419743e18bea07841f0428583c217d438582851da113160f085f5098910460f085f50822383a145c5f503c20a2a141c5f503c20a0a12fc5f503c2097a07ec5f503c203f2304c00b0c1117fe12d85fe873b096c1ce460184b61802292c25b0a49117e12d845e8c671eac31946318f5618c2162c5f305890b2e2f98f1d059520063d58f488fff1eac7a546538ca6195c0c545df82e216c20d5cb3d061a177a0d3c1a703560622280c50116791ff60b982948ff710ec5a247f983422cdc0cf8b468fef06d40db81888feb135c5d284da8fe710dc70044c3966a03d42f084c2898f2cdc25a85c90f3a131a3f8c847108606623f7cb4503321a1c47483c48fdb2cdc175819f03a11fa6045818c8fcf2cdc2ec84c797fe131a3f2cebb07ae3af23f1cb470a0e06c420e47d3807603923e8c5ed154a254a0eacb3d05ca07523e7cd1f0d7634723e6ca2b0d0e16823e5cb3d035a0c2c16c47c39ef63df423f8f631ecd1f0659b85c3112a16623dfcb3d061a03042c547bd83c217d4141843f06f51eee275819f09a62f4426a47b985ea03923dbc3cb079a2d4a3dacb3301ce2dd407547b1968e13ac0cb84d6890b2ccc02284210909079e2aa81e68f5f096c7b682110c76180422f87a98732159c1f287a88f4f242c487818a894f29e42538b448c0f222c04c8b32801717d430387af1b1e1eb43d3800a8f5f093c00547ad841e35ea3d5cb471e8611247a245f59a8203c46a1425b8bea2d1a0f0c7ab03c2115412d47ab966e096c02481e08f533f3412c47a783f6042a38ccb3d01820c4c38c479f833e1e5627e84dc8ccf199c2f3869c8f1b0dec6be4777966e00e4271815303a1013e02780370b551dce5468a8b03310d2e59e80c106951d8633385e701e51d6e68f811d1a391d6602c8755807216aa2c4c589023e15ea35ccbeb0b6d1ade35b86b916a91d4e59a81990bc6130a3a8c8f314dd1d3e59e81ad06260b523a6cb3715321bdc1c3447b88f62d0a198c34d06611d2e01e85aa8e931e64380878c8e8b2cf4175819f06ed1d061898b34846b2cdc3cc86f1046a2f8c2ec4709967a0c2c384473f8f32066238fcf6d0c761be4108cf7b1efa0eb47b08f6683cf026438f40fd83ce03f4108473d9d363aba39acda30f563692397cf73151a3dd2393c0e9005e0392107cda3041e3692392cf551ecd1c8e47581988e43368c3d28da48e3f054c138471d822e2cd238dc0a301751c6659e82eb03260dda38bcda30f463692176c00103110b8617682e116a51b9e37385a48e2b17b459a47138dea29dc2c647119a3e3474097c12b025e0632387c5a503151c3677b8f08810f021c2d6470b9cb2090c72d4709835a0b42382c4fd09b51c0e186839082531664094859a8dff2ff426346fd9ed63dea0aac15503191be62ff845f0732159c13f83e505750d2e59e82eb06951ba6394872d03151b966e88de68dc711145a346e18bda10c22e0c5c101e51b7e2c18bf10ae91b765a3819f0db72d1c27184748db32cd435986290b111b565a482390da7153429a46cb8d962d1a367cb330c3a22542dc46cd968e06b420e46cb835a1ab6283841c8ab3222c35644e58ab21392364cb330d66186419b469396861a1c34946c5968613ac59b86f7153616821a1c8830869090e1218343167d1b0e4f189ef07c51afe275804507411af60c586a901e51abe44186ad8e5621ea099c31109a904c6099813116a51aae2e280f28d531ce439b818a8d4f1cec26946a58336062216bcb3309021a1c2e482d68d4712442ba81350d0d1a8618582dc8a23254c4ab815d0a211a7e399873103151a762e380f28d37051c0c885b08d2f0e8c5de83a689eb00c427a8a9b166d1a560cc834511d22572349cb430b2e168446c86f5033105a62d081690915) (ReplayFast.packedGroup 6 0x1f3c141425f89120a5a12bc0c304be1c6a061ccdb19ba095c0618b3492eb374c6f388d292e717b450a895e92e326145a0496d906a3aca4b5c54708860fbc5d9853c92c326641f7495b8f8a1f1c0c542b185d20ac43db4959968e16044a6495782a209ca12fc25f01fa1f3c68446dd968e110c2c086dc92a3222c2b246679226199a4a7cb4709c2110c3fa494d833e252e27584d4929304640988574928f06b4350458f878a307c2c74157967a0b8c59e823902ad00be01780330749251659981171241250e59e88850add250659e87c90add13ee75d84fb1d7924fe12a8dfd1c251be675d86f91d7924f62028f54869f2cf4171834e8d572d0c21e81ea880f052423440ab8156101a032c3ff00ca101a12ac6ab04a913ce35584f284c31aac130460f8d56183a10cc6ab043109463558250850b1aac142493388422cfa31dc04d09c2137212dcf61168a0a647b5825b0c763d543018f5108fe3dea2a1c53f0a860832288ca130a21249e59e823905ca22ea0eec54303b9248e59e858111f92486599803f01d9247659e873709a1246e5a3844f09ad242e5a3843b1213138c26b490785c61a82482c9951691240e2ab8eee894b1294253818c889311245a349018bce1632196c32d0ac6175247fcb4709d6067c26948fd967a1f2c5c187088f67368c3d98da48a1717b4455850a91f73aec4bb8ebc91a710dc6fe46a7968e1cac46986a68a8b15140ee48f9922e17ac4a948f7968a16ec61785d491eb2d1c3828b9f086522362ec8be30b3521fe43f888d16a923b62f2879d0f1d239e0028198901b2bf43e4880c8b7f2cdc3ce85bf0fcd23965a1810709c22382471c27704e60be404d85b891c301ec23846c78d8e11d246fc62f0af5237647585d291b72d1c275819f08e9234e2758b3690ef028c43b42a185420a6c5a9488981462222468c1790529228659d829d02d620aa43ec87d113a1642286cb450a1a0d52385c29f01262282355ce2105f2387a085c70b0216195c6cc410b821636c232bcda31b4a2ea46c7458d8cae1aaa245c58d185e122a363c7f90d4e2cf2360c6c10d8e0662336c66d0839114e11684530bbd09be5d5826e86ab2d142b183548b83244c2e046d396920c043694705889e1c123acc1a30eb122065998421008a14c21b3c36716911986330866503150836106820916a502ee0c68489012e01860308067110202ea467cd7d09e22cdc6d68daf041e363c15e440b83ca0c3438a878e86ef2cf420583768e071c0c59e46a184561a82466c64d10f5232e7828f070aae3bbc2fb48c9967a0b9406282d2918f2cdc3cc86f30b35231647a8b409187026c19448c1809203ca45fc09904e122ee59e82d3170e0b62305c091049916de3058deb1bbd04f62db813d0b711ffe172823905b918ce12287be872b0e542b285851691111659a8d0704ae03f2120cb47088a090426d83110a2118c65a183e316aa2b4c2eb45f38be618ca165c2cb0c650a1e165863084ab095414341fb83f636c2385c10b1b6518ce3ff863285331ffc7ad428d851a1c2c14c8ea491330a347504835851a3a7a162cf190589080e22a82028cdb0c445a346518186194459a45698ad22cea17ec0c30cda2cd217cc2f9166e0bf444c8b328cd7030c3358b348ddf037c377449580421252407c835168d191e59f85550c8d1fee275880e8c232cf445586108ccf1cb433344c381be130a3acc0bf0eb11eee5a38aab154a1fec26d46c58f762d1a31fc4e10d890d0e1a18b3c8c0b18145a3445786e218fa12ecb450ac6097210bc00d042d065602b81948663115c19846f992de13ec4bb86f89093171c424485d90ba2cf23fac7f5168d13c62fa84f09173161c5a34111966a028c08848b79692124c29a48b59692160429a48b391e62d12457c44f168922a65a38327114f138426948a59e2e0b123c5c5ed0f151bbe3778b4280b7016c2d546fb85ce0b7c5a946ef8d0e1bd42eb45a58dde1692373c6fb0dcd228611c889b85ca09d2225c44b089a0622066c0c901960622061c0c3019a2cca449c5f30c611d567498e9a832b02fc0ca875487bf11fc5a243db87b60f7c5a9489185060a2c21f820f1b1d223e27587b71085106620c8b410aae2cfa444cb3502222dc4089488180a6015413a487980de0622400cf05080b200478a840480e7008400c856503ca01cc0518b3a80cf0194035827480c30184033827490ef008400c8b3b061a01ca39fcb33066e2f7c25b47118f3a1cfa20cceff08323c02090c021003e347c68e871102422ccc3e78b348b2b2b542ca43df9d760f7c75e43db9d7a0f6c75d45fb9d762f1c75e42c18bf60b0243ac9991681119e489846690e7284c2f689568b0b16145808b3c90e32cd4509857a83b32cdc0ec8b6d03ad1b4659e826917ee164208ec11d0da22cca437cb370b9e22642cc408d811a0632402cde71bf91c6e5998cf31009125618e871a89130a74244448d891a020c24a43699326265c0c5433187d60cd41b483308f9b2d0c56687cc90d306dc00683710076215a42fc03b0741217616c8b8305a10efe1df8b3490b7032c2d54859866a0eaa42bc189018a16aa42ac5eb109f1cb4425c5c301e52126396856c908f0bf4172836586ca2cf23f8cdf30fe237d2421c3a517760e8a420c4e1091d127e270849e849b108c4f3824d167d20fe05e80bf0311)) (q (ReplayFast.packedGroup 6 0x183c12743998432093a144c399051109fe1cc827e8c4327043104a3793823b9a4e2c9c11dc907ee0fd89c48217042c4e242619c3209824e1cdaf13850b061608b4693b728dc5a445018a022cf2325c64b166d17162e28b328a8315045a4496b85fa276a104c209166d05de1228176929b25ac5a4490f929a2d1a480c73912011c163828b46901b19a440646338c662cf2377c0f70ddd102e185840a892b007c24a4191889a0642213c0bf084d163e2c78b448dcf1ca4373420381e2080a401c90f100528f651e8b3a80d301ac034497592ea2cea37ec19d0df9152e01f81170416014403b44f38a9613ca524cb35142a17b44b9850b148f12441a2444b889628da522c5e10ae9290e2a4853493e73c247768ef68937024424d459593e61652520cb450b1e174c5768512920f064c4834411882213ca256c4af095a063250bca171ee501561478055052900265738008947f37f42974a3d9bbe25d21e9c3d3091128ee7768ef28b072cd407a8582947300142444a378a8e0c0429e4a358906153405d46558caa19640c54a33967a0b8c11c82d89463259c2f2895e82b7056c2ea45d19ec22d145a18f4f08fe174221fc43f0a41152e19784370a95271e23288f683af075c5b385a6919f233c4e149b98a56287a477cec5138d1c6622282570e3233c228fcd1f02463472238c43f0a3e3692235cb4308e22e4423546fd819626e22edcd1d024b049437e451f9afa176c59b44b391de13ca258cf731eea0e2c25984b10a3d14265a28a7511d2174a261c4c3033106460c88508945b00f41d24a29820603d407f87ee91a7234c59d4a27896211c23d7c8a5107a1eba47dc2991ed516e602485b891df283c2a548919d763af447d88908bf723bc3e8434b888a095c1a58cf083c72cf406281e2844f271c2fd8226869f0c341a745db887e030c2ed8da2944b385c1304a239b5a270a409c3c9102528861dd8da4943f3b0c4e34a1d94e629c459a88ab0bda15d4248821f843e1a1a1e9c3d30541286e15e843e943308f411f818883572cf406081aa942f27f47ba427384e62e3c13a4a11887e374a507c43f0a4d14e62a886f90a71281e74e8eae940b149c4c34a039d86271c77043c58d0e0f124ffc83d1f4a27fa12ace1304a9280621f8dd31bcd27fe7b58f7b08be1dca37ec12716a5151617b8544874f0ea45b683a68ba318d441e86fd0ba127f625884b3031927ee7b984a51ee9192e3cc86f30b3d17a602b80bf08ad1776330818b0bd203ca284c2470c950d262848348884f00ec01a42fb85f6109c2a2457381820b942b945c18bba1702413cb430a92209a280c8ab0a0230442b247538ea62d0a2a0c55d0a8214ea4fcc5510a710ab66f982ad1be90026456800893ef028c0c649f5829616c2236c46d168515ae11b81990bc215aa4f8cb3d12b6250a378cb370f321bc42ec4305860a0b7c16c49e995b62d524f2cb45166e29dc379858f02b207fa4edc65b0c9e1c0c59a49a39b1e13144d149d5967a08ac3e549ab82da06224d1c43f0f1a030a4d0ca190011058e0b189aa8f4b17840cc47a38f461e940cc496f828e114a142cb3511560a1203ec2f9111601f215acdf3056a37d22c1c4bf098617845f88582876b051c2d8412d823e04b43c7404b838a066201bc037009504361da810c8b8b19642e285b8912325bc0cc402f9a3a0484017818c8acf17ac46043e58ace0f923dec5030f6d096e4d1825a8187268406188908f5f268c3d746039342030c3de45d19346180a29cc5390ba1188629c8620881314e420441a581860692197c0c313420cba1f0c0c313420f82262c0c30989104606189a108210a2e06189a105150a0e061828281fb030c07e443f934210fa304c9a10c11002e4d0800b1b8e376a1ccc9a307310f964d183e4938f14e476949c5934237124e1c9a11b85270629c8ed484130bbc10481d6937f054c2a484728a1f23cc2e943498a1e0d241c4404b809616aa29ecb490a7a2ecc29a49bd8c9a12fc34849bb968a1c0453b858e8adf08cc122856e937300f401a47a9829216c23a9c1530a9211a2142cb350c9a285436c875284a3268429c80c304a217444d282848ee7268c30087a883b310dc6ee407d966e05340ec807d04ed129625281c50ee526ce4ad83428a5f14bc12a408d966a284c08d4069815201fc0c6403380d200cc04649b1892214424d5c1410b61269e277839e934b17ec75349a39682268c5a28fb515da3eda4d1cfb50ad23eda29cc8751d9d0ae66f68538855b0ab459d42b585720ad40c6464b8292192a4d0cdb9046636ea4cecb4709d61b8a3f9cb3b1bbe37ac3f9423384662cea363c4490d8d264602183a288db11c45ca846c927b3c1449e498f80860f3c421498d8086123a4c5c83d1ed5262648a891703150e8602483a090bf108442f497d8fba25f24bfc42112fd041e5a18341020d1a960d186a482eb120c0ba49878a9613ca420c18d008221024c1c037108511565a183411305012622a8049166d260e2a3847093030d041d4497f80820eaa42ac659122e2152160c04d0fee134a13cc5f7058105d6244818d012e09e20aec15d02ea0272154cdf3055237d24becdc9086e37444024177861a067c17580c10b020b720afc15f02ee02724bdc0c3166a34243ad828292f313b426a49518cb625424bbc14b027d1c6e0618b351a0e) (ReplayFast.packedGroup 6 0x2b1429a4b3989c21fd2162c2c51e0a3c1c2ab8edd0bed2cc64458b1a85832d1c27082c088c7118c59f45b58b6a2cf20e3c1c708a12cbe37981fe965b222c1b249a39346286a16bc2d716652cae3fb841c96532cf434f85b480eb2cdc27580450842123c1b580750d7e0cd43524af1968615545a1833915e12c9e77f8800964b0be44ea466581fe1322103c33f08d5063e14e8207031d0556780841902a9132659a84bf033218a42bc407d966a179c33284c880d7222c03e806a902301241d14647967e0d043234463866a0ffa230c463029e118434b806510212c8e2758842964319a450980ce84d315946088268963f0bf432d8484963b2cdc445872b098d2c6e59b872b118d097e12f8b3a963326545a440938ac2024a58bcb47035211741094b15968e138422186e2810b023c042499f932a2d0227aca9909e917762ee85c306c517764c4899f0bb9260627089809627136c3fa8b1196022cf2587c2e9055e2c3604b8272953728ec785447b953611ea585cb4709da134a584c4e5159a14f2583ca2306f6233a582c19f0e762cf250dcd8f166e35ec1bd8a1a93a308e42a68814939327244e88b5496072254378494f8622253a4b9caa512e52bfe2ab8edc80e32cec244818d08fa01c4415498d968a2a9447b4983947a095204dc09b01320d7a1c1ca090705181e783840484e30be43038270916713fc459492196860d0447243dd864e260c0c443d5932a2d02158c29d053e0ac41ea83dd031922fe2758019003626323d8c2f5117d12562f8895280d71a040c6406380c601aa215c3730855027e283836b0f61021e04f8086880f2d0c27181bf880e2d0a03bc921037e01da155c495054e0aac5a944d1967a1aa426847b98cb60bf43dc8b3295ef0bbc13b45bb862213f42dd870695eb13fc3d84af385ea1224030814d08f92bc65a1815309312b2e5658b4895df2bf45a4858515fa14f2575cb470b0223fa574c18906b6069e0d3805a906f2cfc41b840080d72cfc035883715d1017e0bc828e80a7014c02f840095d301ac031840085c32ccc17080ec947b095c2fa8d99144628f23b9c45f0ee508d659b872b046914ee2a68b0115fa14ea572c4f909a9075e0eb8b36845f01341174ae3968e10ec27f84d88ee718043b983e5160209fa2d6c00d060202442d6422384462cdc1bd4adf84661f241394777966e0bd43bb4add91e628544a948a991522d1a56acb490b021b523dfcb3d05ca08ac3df48819666026417a888083b333cc5998b351a121d6c0ec479f89d61e7a568c7f70ae52b3e35284eb09b92b2e2b183608ab322ac2ac4ac9930a2d02561c14b08f923864708468950f222c5434ac1817e16aa55fc4090c45165654b8594957b26145a042fb8afa0bea55bc013002e2ada157c3c9079e0aba55dca190da52ae657389a0956f11745474ab58b020e52559c19715631924102442b8eb20622159c8830dee166a157c2b3055d07f62b0842b03f91e5e3888796955f26145a0426f85f209ba556c79d0b3d2a7e27684da92ef15d4248821e80c31224030818c919b08b44bb422f831208bc4bb484191162332190c3190641207e14e829f108109be137881e951b0a943db4909832e2422488c91112b50ade0d88a8c85670adc159818c94e7124c26e473f96760c6454f461b9f06117a16bc2d70902186c39f40938aba12ea030c09300c129c60458488843f29c4539821e9297065c4a54aab85f2222c0724aa785f214c2178c2f101dd2a7e59d856302e60a3a3fecb3b0ac61ff22dac88312b616d2402cdd1100a095217dc4e705f52a2e2788a2306f527d62c080c1151505be0d4823d02de27d2444cb35022a222254aca9b09b52a4e0d0841c951f141c3f1841d151b06a40c44a8b835a0c4c3ff4111966a04540884a89910a2a1e32d85b4895b37f413041239a3e34740918121095a176a53ec25714f92a164c28b4086230c445a3497b966633cc4bd4a819d8e188253fc5371d2529f62788a2294f72cdc17a81d09153110c454474581821d123f6cb3709c6054c3f64a5394a63c22516c36d145929e62a482390a6921c657f8b488e2b1c54438447189c6054c2aa847285132cd4683847084b30a2412c4a6d9f4a096a526ca4d1679291e59a88ab121a2cd43348a1310e617b45234a6b9f4a14f42a485d08bb7176c68f46e1942a1b82534c8f3142a1f42533c261051929962f6849094c722ac39b86a90cc2237a2c6c5eb0b19298635284d28b07037c2c149b19e0a0b12140cb351156284c4d8427b850209ea52fc8991d650bfe78382c4810b092404241dd85fe077252ec2cd0315296e354870e92df066c4b74a59967a067c0ab8b871465295e123833294ab092419942bb80ea063213fc27f057518b659e87c9110a18b2529c4111ded294659a8b45137628342c785830db21a1a096c12d03311b0668f86c11a39293e5e98534949b03f412b8d0919e618464428610949703f415e4a218c521ac2208cec713890f8677685f684eb153404c82748263347c0988d1c806f00dc0c4426d966e0bd413681d087b33be478442259b4608946d241d99b920f844c381d908210f4e12483228443088419242b185420f641e942af85620abc3db432396760c64191439390560a440538392938328846d148698dea16ba307c011001e21a2146c60f0519086610c828c849f)))) (q (q (ReplayFast.packedGroup 6 0x2d244c98999168e2a2c12b8cf101fa341c17c89dd0b0a2eac59b826f0c662cea0a2c9df0d06221444588ab0d522cdc0ca85810da208cc5d081e7167615a42b18b430bda1ac44da898d028a2622341cb471516095c67880fd1a0e2cf42c08bab0e8a2cda0e1c1c3164906564c28b3f132a2d242a6825719e2222c59b88ab1232266407e8d07032a26545a4825719e203f468381771675065636882330a6a293c5a28b3b010a124c0d7819506a20da2137cb490b0a1a0c33b888510a22134535876104de15344ca8b4884df2cec04c8b4904620ccc1de826f168a0c1c52d4745968e2cf43a2830d16752eae545825719e203f468381e111162cf4060874f1753363c1bd8b8e974f222c7058ba38fe628925d0c98513322cfc2a68b9f899a2f541b0409f968e29145ea809e8177006401080ba8c07180c293497992f22d1a408c989154a23cc504881106d1071e0e3815493932cdc2e187e691f323cc55288f88cc7272477f4617967e0fb433146138c26185c4d28eb28237046c59a497391e625ca353cb47064e1a9a5cec25705792e6e50a86b08d4f2cf412b8cf301fa3424353861097330da45a04b97968e13ac26c49438cb6250a5cacb4709d6135a53ac65b1412205a46ccb4311b229d42cb4b9384622cea469c8d304a92e461188b3a971f36645114b8d944a08e4704481d99e60a222cbc5971685125e3278cf287fb1124227809c878f207459e408986e2217a019c033063a02241fe401d8042008c00e8b430a8e125a187cb33097e0f1a181c303061e2d4a245c48b1685243e188890e886b2cf445584348f2b0dac3ca49b993723b825c5cddf09e52e266f58e00940b180c5024b87969209145be479785862d02348c72b0f2d012e3d9804a8c3b279c30e8690970724641b587d0948b2d1c283836b084925de4bb8b34859f0fe459f421f966a1a1c10f8a44826b2cd407a85e3026a2552161c2c3059e057a48bcb35141a22ac53487150bda245c48a862f14c60d440c5415f930a2e0c59f415d968a23ac0af815d04352e1624184eb117e204c0c648118bd620425c1c99513321b5243bc87716752dbe5b78b3687d328241f44b7f968a1c044c64b7d9692158c1fc469b82da1a6a598cb31166d2dde343858e881f3bfc2078f0096e706bc40345a38f121e042c742c9967e02642a68462858726541618b451692113c5a342c3968e168c2248b7316860b24161866b132a2d2422d845d018a03345998b3511562dda5bdc9b501392dde2c18b35141a1b643438b771675168e22789048b2f165c60085a296f330a44ef47578dee1d5a5bbcb45154a1c544798a409017141c4054b75932a2d22297c8ab0b050cbe19784370a5d1b7e36f8b3496e72dcc5ba8b4908862d1a4e4c9c91e012dd64ca8b4085530aa42a787f096e72dd45b98b3e96eb26145a04b7385920b3c5b9899516812dce5a4854710ea14d2140c5ed0501033e43a80cf07de2cfa4b0c98512c22cfa3cac4e10f2904ae095809501c52dc621080450c890e3e486838e96df173c2cc48a7914e2d1a566c3111589289e1b586a693fb113c566412d8a1604b23d3cb35115619a438a458d83161e9c2c6457589d60dac4c7437f9686151c4fe857506fe053c0c6457596860cfc5134135892215d409a819896db1bdc5a8435d89c20d725b5cc0b0b39296659e858114b1296e0c580f102a6296c5178b428e97068c1b8874a96d32cdc2e7874c96cf17843ce831e96cb2d1c1b986ca96c7091459d434b821607ec0f085f51b1e0d2c6bd4b61968e0dcc20e41a7818e00ec0d34b5f846211f2025c7350096088a0fcc2330f9207e2001c451000605525aec985168111e623c8b48959b13ac1b587948c7b02644e845939692077c1f744798c7a2b342c9420788f2081a571c4e315c5141627c850516a52d6e0c4804d0f5112665a183390931154e27580450aa52d665a48547087a2b2a074cb3305ca03a2148c0a7052120464a9895f01e60f444084b57880a0f861f08f068f7f2cf43df8ba50355293e5a48a4f0999125e5a1843d040d035e67980d719e1081e5a1818d092e081a5a8cb370d3e16621b3c56906ce2cea3f1cb4706ea1f8a26ccb4709fe113c26c43518bda2a941a84b25863201741024aed9686138c23c41e785ea079a4d1c57f16a50926123824906e5180e12b89a28187180c0618b369487290c5a445698ad22d145768b40960710dc59d4af58b9e222c3484ab7966a193c50683be951f1c1c4c64a6b8316179c35e43a186d60e820fdc1fb1b46042c0f08d7d1af62e9c6d2406b910a01aa51eca6b16910a2e1458a3c834f00440d349838516260a544ca8f168d298e5318b34950f222c5924a5796062cda52acaf5168d16b611f85ac84e3220c138490992122d1a4a5cab7168d15663268558919b2a1c59e445995122cf20b7c45902dd163639c858c8c23184459e442592962d1a0eec42503b9225e52a8b488e271c4c5a145df94ae2d22004caa3001114ce22c82470bbd0fe65a483f90a65164e5a48c2b0b2509a61348b3c810b0fb40424087817a021a04fc09f168d111e22388cc8b2b225c2ca475986ea1d620aac1551dfd2a2e54588ce969f007400c8222969b008c00f82228f2305e40f7879090fb21f459e4b4b8d0e0664475809c84032d0c0a984ef04012b165a3841d173e136a272c23309ca) (q (ReplayFast.packedGroup 6 0x16e0e88281166a1ae45a381ad166e214c4358b0106c62d240a28e9316861bdc54c859910fe247c4978875057a2d1c0d68b0106d61b2c557850700b6124c59f84d50a9a10840478288857b09ac4394289872e0ffa140cb4706c627d45a4412d892204b20e8c6b916020d8c5a481451d262d1c0e882890d722d1c0cf871910d621b45808363169224641b5826b050205dc59d42898d8a2bac5a2844316860b3459d8177166a199c1b48b4085030a0459a426b968e0c4455288af042507465a383631692074407e8d0702ee2cea0e8c6b9168e067c580836316921ffc0e8830d1675074602286b9168e1fb45a1819f05d6074413587191b1e07ec4678b2b1afa0af4430886d160205147498b3505120e040728b3507020d2c07742898d8a207459a8d8f1afa0af446786c50fae33cc14489751bbd207653387d7103a2dea3ebcb45059a1a0c1b48b408e331ae4580890716751ae63eb87970d721c642428b3f130a2d0238cc7d70e320d8c5a489390d7233cc12b85f5021635ec5458dd716562cdc44187d7028a3a4c43887c70f8a21944338b3b1bbe1fcc533897d10f6249249ccb3513ea2d1a492c46716f22d0243dc93b12721662438cb37115619a435747d78d7233cc3eb86b919e6095c43888cf11061cac1b248719c121ae467982570bea042c0c947d79c12095c2fa810b16262c1c0c947198d7233cc12b85f50216363c6cc8b070fae1ae467982570bea042c6c78d99160e2cac43887970e322cfc35c848490e3286c5bd8a6712ea377a3ebce0903251c664c28b408d73196c0a28e93102e28245a046a18e561c443ab45dd8c3226f20c9cb2b032515ce4928346888b2cdc4418b6c86c726545a042a99b320aa4511434b8d7602320d5c5b70355064e10c8193144909be175826e84db289410c41ab974608620c9cdd70fe505160c98d7d03c2042c59d8b5b0732093c1a587f31c12382c5a38d7d03c2042c6eb88cf01fa3424455825719e605146838b37033e29ec13681770ae6098c1358b4915be06aa1a5cdc91baa0ab20d5c0fd1a12095c679864d160221ec39c873706c5064e222810b03f607842fa8d8f1af603f412b8d0919e61a8422281ab069606ac08585f501fa341c06081fb1b1e07846bd819305d62c042ee434b8e320d2c43846a19c122d3c1cc8b3d11161cac455864d072a11045a48855168e065c5cb8b45154a2cf445585ed1676377c21b8b410c1a2b743048915136637222eec6a1167506ae08585f504ae33cc07e8d071a1207ec6c781ab0bba2d244fa8b468357042c2fa80fd03f6341c6c781e11af6064c0d58b3a8bbb156439586b90fae1772222cb5f16762d6c1cc824f1c160ab46eb8b8b16922d1c5b58444973703f42fa4b8b932a2d025b5c1ad05ca16043cb86a0888b2ea45b584450be92dee6eb8dd305712dae4fa8177175235ec0f04b5f9c120e645ad4b4f821607ec0f085f51b1e35ec6be80fd04ae34246798441013e2d22156cb3b1bbe10dc5c442a9855a2d3c3d982a896b7377c59d800b086e18325a8c0a70d762ada595c00b1bae16da589cb351a121d6c0d2459f8b3e2cda54ec56105411636383858c86a31cdc4558350911b27b432d8b7888ef223459b446d968610ec589847708d9079e27581e68b5b004c2d6438987122d5454e895c871b0ba41c688e095e32e2c59d4007913a001a476caa511da08dc0cc4ae7932a2d02414c0990a9a08f4414485f889a209a3d8c34110bd1b463d882f5029a063418e86d08a9f048428f854f0a451dde59b8b4315e21ddc0c448cb8bf2232a568c6a516b52ae619386e294332d24499c3010da9058659e86a90c21050e0a1816108ba16c215dcb37067613ac15d48ef8cd210d243fc047008a1662428c851169116462c88bfb0aed0f8676e85f907c11e6e59a85e711561b7a09ecb330b9e04f2113c227143d1ab65a48549087a08c456542d185fa196c1684695968e160459546478a9a15461ea8b9e8a1b16045684463943e23bc4d28550869b026440a42c985922cfa0d9cb3f0842191a0c3cb3f059228620c2c93308c5060e5a381b30d5906065a2834d0a19001e0c38185030606043cd887f000d167e5b5859e8bcb0d141a38aa50bca1a5238cc10b03f607842fa8d8f0e3235ea3e9cb330132108417287d290832ccc30c835e876b11741da47d585ea128a026c04d0db51ae63ea88ab108112de35c84b6954726dc5bd4aa1810a124a535c507157a2c5c1808b3e94b72cdc05a80b11532171c5a84a3d85f2220c2c549b58192126a4d0c56915c20fe22c3c27f0b0e096237ccd1f1a3a048408e86f893332d0c1a084e1087623841ac82e912fd0a8e1518b3a8ba33e0c5a38b4904623e9419985d1088628f247acb4706d623d2480cb49160208c45be844f168d21462278b7c909b2a844588afb15711d0e4558afb15ce2a8c4d044a19676158c250467d829a2d7a164c421059119de33b8b49132a2d0233bc1451afa35ec3a18da51446222c3e78851028a35f44458b3d047235ec33e8677168e0f9c52c884d03d1214667882570bea06946838a59168d21360f2808c8e8b045c368c03f01dd1a162f68b9a8d07244c4804145828a2d02319c83f01dd09be0cf837683cf1a9426a4195954a2d120a2c985167e26545a48993168e2a2c12b8cf10d0a19dc4cb8a0d0cfa05144c28b3f132a) (ReplayFast.packedGroup 6 0x2cdc59d88cd046626945a28b431366261459f49b390ea2d6240bca09102d26964ca8b4092af255c59d4999920a2d021d5c34107551ebe7a88b4305b617e42028f0b1eaa1eba4becb3d0cd2140238fc0990e3d0c861908b3a809b2d1c009800f033601324bac021003e006417c88831116018459949718242088a4b0cb470a0e2b122b9ce9b0ae5255e5998b350eb633cc6848e09166e0dec6bd84f31bbd08d659b8883046924ee5ce8a0f130e3a9c4fc86f904a124e6007865f027d24d674e852a919726545a04753810a1fda1f0c4e30ea50b6e46583e081b72cf416d8ba50b15036606d80d90755097e59d89f704bd24960d08b37160904b659a85ed025a046a340cb37032e13ac3404899950222642fa491f84ae2ea46be48ef86f6292c50748e9853a255a467c29f16191a666c786988097012c50748af8822184c44cc9a51d5d069e0d381888b7313844c08843084616e23fac3110fe921ee0cf82e305b915ae455872b0ad5013e0db804e90e710ec27e836b1671219607886f71686151c0834657966e2a645b7449f8562127a12bc2571446270c32b8b9c894f129c43248718ad2158c2e9450f8ad2158c287486d8aba15843db4867886e1a9a432c40500063c12430cb351a0e1f3c262485394461eb407e4401941e1eb42784097812e100239fcb3b0cbe1cfa2b6c5eb0ada24a42cc483988ce223241acb9506621a92250c2470941111659b8a99088920763cb82dc8fff0c0432342b385662cda0e8c1d10d191fb629087f28faf06bc0d185b5166d1eee5a48581170d076e0ed89cf139606623b0cb3d0e721402323c5630462191a38cc89516d11b165158b4908921b145a08875130a2cfc2a68acb1675171e5ce8a0e888b171c22246c594562d241188b3a8d730a8c2d746a79bba283a34dcb4709d629822cccaa511e6257a1b1c4ff15650d6650b86370bfe09641f2845f1ef63dac7b0843d06b109b659d8ddf086e064e6f384ac80b71ae41b1805b1602064c5a3836b0b32363c34d826d0d32341c3ac8b3b0d4e25c459f426d84da35f40f0805b1c121872353cb4904622d1c042849309721b4a136c5991b1e002c02d8e0904da166402d88831b1e05147498ba90d3211b46848cf306961f1c3e284670b9e1cac5a0876106d109b6293826c8d37382459b8d7b06f607845c7861c8b332cec35c8b4706c62d240c98b01148a2cdc6bd869b01fa341c2f48a6b06d6141c55e8b3f028a3a4c58a8b4315321bdc441894b010a06242498b0903022a4c24589350b3103f607e8a231386195c525469b8d722c040c98a451af6078402d8e090c391a665cd8d9913862ea46be8a4a8c432cdc6bd837b14f906ae30481aa8c3b1444290826d8b6e1fcc13641a597360692309cec9138917ee7648a368beb3b2431045e39132184a2efc8991d69177641a86128ae720d475a42619bfe098212acdff04a907ee0fd8dd48a4f07ec6eb400b83f6002a085c10b1ba914860858dd68a23042c00540c381861482278c0c30a4d12de0618dd284af095c278446d84ae17d207ec0fd09e10ed6276831109b50e362368b46865f0dac4cc428b85160cba0f3c1e7168d0e161c2838c809b01345a3439797422d2209ac0df02690db64d98b3c828706a40a1434b91de2cf2163c19b076902ee00f80ba857b2b5c41c41a786da069a144c99516910a0625b8b3283f32e7c5a441df845a1a6a0e8c9971681064e02d86b9028a3a4c5fd890d03be07e45a28193021617d407e8849057a34220c9c1d100b638240c941f986c62d2435c81f904622cea0fccb0110ea2d245278b410a9a261459f41df83a2016c7048d7d03c2042c0c941d180b61ae45808363028a3a4c48681df00b6051474981f911061ae45a3805b16020d8c5a481451d26074435c81451d260d8c5a48b0100b62fec14482c716762d1c0cb8b97168a17a40428b410dc20a02163cb3f130a2d020e8cd7b151603f412b8d0919e621d42e782c7168e2d245808bfb051217a40e842c7968a113c27f8b170426068459d87fb112e2ae20fccba90e5617d407e8a4d058e34220efc8cf01fa342443a81df119e2d1c59d8b49089e225c2ef81f90d4d077e5a28a69168107465a48b0117f60a245a3890d1426074412b8cf310ea275c59d81df167e26145a041df942624345a4894d010a2d0c24986f715322c2424581df0ae50b1e40187c506d22d0215eca13110623bc2fd895a8513243459a8d07142603f40e842819a1203f42fa8b470926233c5458ba9109235ec4ce832703822e620efc5cf100622142f1869915ea187430c8615167e25345a18a990d1a1a4a0e8c5f5168e233c5458ba9115621246bd819713662e5c2fd8b4480b71e5c0e88d7b03c2042c59b805b17522cac144828103a235ec0f0810b166e016c5d48b2b0d72214c435886116020d8c5a481451d2634240ef8cf304ae286c5bd8a6712ea377a144c0fd14362dec53389751bbd077e50985ed168e0dac4868235166e27b42e78b690ff6077c5a18705068a1eec5a2895f11d223b2140c1451d2624340e886b910a6016c11a8b371af607845d48b47021621ac4308b0106c62d241408a1b01fa095c6848cf30bda27b42e78b691686077c288826b058e25845a0428196562dec53389751bbd077e07f85dc80b71ae45a38b0106c62d2402d8b1506e20dbc0ef89611681))) (q (q (ReplayFast.packedGroup 6 0x261459f45938cb61f242c945a5968226145a08b3b167e0fc44ca85a5046621445a345a58cb60fc43c28593968e1a2c0df457788c63b820adcd9910a505660ac815a8abf09141618642838705b40e185b088570214215453190ea253216dcddf05b62cea26ecb4315b2235c2e544b38bd62972226c0fd04ae341c0428cf087e30fc44828b4087e30fc44c28b4087e30fc459d44178bd22a8216ec30b05860b721f8c3f11682196c3c288850bd61de42bb87c506d1076e42281da87e32d0459f8b470b02091416189070bda2cd45a28aa50ef21dac3c08b41058616040d688f3110a17c459b8865078a176423d804907e20dbc1b8899510ea105a1f8cb4511e62c5426a86e30b562d0c0fa849307e2263220bc5810b262d0c47b8569100d1016343863e87e315a419043c5966e1dac40d426d942209b20bfc17f13d10e3e02487fa871b3b74208435f943e17ea126c8c3049901961a0854700c90d6659f8421011e037219fceff082e3c02120ce9b04810ca659d8e9312da22bc4e58e9a85b728444eb425b942210fa125c4130445064e77b88931e1222942e8411f9ba2064a087c11f021d09062ef88ae837f2d1c227824a823713fc48d411788922672089c44d037d043e087832881d70c9c26e40e1945e169206ecb3f0682151c1ff40d9966a028c08a8112819f22ac08d403381ba03842af402f9afa095a015c443089e0f145a14029959206dc0d18b37036235ec0f08ba91b1e00ac019802516862cfc4118cf1173a0cbc70485210fe628947498e9b0bbe13844cc84430a9224841a0884308aa02840178b3d1666196c40c84231e22002c2db828d0bba3b7420482411ea20dec0d78b3b1bbe2d0477680291b9218b47d280cf0052372459f8b43168206dc59e802b006600944118b330cb6068c59b81af1156264c1b640cf9a1213cc2958613044e3bdc770862b15363bcc44988a501b22c04577838d019d03665bc891513e100a64cc8b3f16762d0c77681b703462cdc0d88d7b03c22ea46c7802b006600944118cf1173a0cbc70485210fe628947498e9b0bbe2ccc22184e11e22002c2db828d0bba3b742048341167a00a424388190a9209047a8837b124a026c2958613044e3bdc770862b15363bcc44988a501b20d9422083e715de0e347d280ce81b326645a18443006613840158f111dba06dc70481b103462cdc1bd8d7b1b1e009459f882319e22e7404d8e9303c22ea41978e9b0a56089c7708b3b1dda14843f98a250bbe184c77b8a9b114a3d4400585b7051a1774204862b112610dc6ef854912420d044218455014200bc1208b3d1a12094416d840501b22c0457e838d1f0629b206ccd09119600945a1803300562cfc4cc844309c22cec0db88231ea23c440d18b37036235ec0f08ba91b1e33c45ce832f1c1214843f98a251d263a6c2ef8edd06f6026c2958613001616dc14685dd08123bb477b862b1126089c77084370a9224841a0884308aa02840178ddf04a23e947c187ae819f3e0c1f88b2704b5026e59d8ddf086e12ca019c1b703462cdc40280cf124a269406c8421134a20144cc81b7167a068c59b80cf013624944be8b35138600a4012802b01d6196c3da80330a6103ae40281b7019e24945a089930fad036659e8b3306be1f7c46640cf9676249401281a3036e00a459b8805134a2cf404d80cf0cd20d945558423071d033e0db8b3d134a068c59b809b004a00a44028b41102e2ccc06c871d036e2cf44d281a3166e026c5a189990a8e08c44748925004a00a40d88d8f1c1235ec0f08ba90a421fcc5128f51100a26cc19789c31dba002c2db828d0bc610245a08eed102e271427d89571d3a177c2088ef70c562cd45998117063a05547848287019e26545a040cf9686269419f88051332151c5a08f511e22229441e8f831f4a2d0c1ac890d1412130406740d9884203aa019cb430a8e110c2708921068200cc06c471d836e2cf44d281a3166e026c5a189990a8e08c44748925004a00a40d88d8f1c1235ec0f08ba90a421fcc5128f51100a26cc19789c31dba002c2db828d0bc610245a08eed102e271427d89571d3a177c2088ef70c562cd45998ae71f4a3e0c788889313ee1c7418e8155067e3c24452883d09c20d624fbcb33084203aa4e2cb3d166e026c2a3823111d22ccc0108975078e2cd418e842101d5205e59e865b102d270e4c28b4093672cf45ce8a4b19e62cb468449a59682261459f4805900a06dc59e8afd16022d0c43a894d1675201659f898516811dce21b8804865f0dec50889f684833c447c189c31dba06dc70481a31af6078459b81b1175214841bd8d8f136633cc5ce8a110572289400585b7051a27dc2f184090056009459f89a51f4a3d8c5a28999005224945a08eed14122ccc5a188230a6e151c7048d7b03c22cdc5d4852106f6363c6798b9d14220ae451283ad08863d4459e877316662d0c411890d167a2cdc52f85df1d4e3a744ab84e1090e0cbc45586690bda0e540e282408ee7104477b862b112618d43b98f7b1ed620f44528f0916662d0c4118443167a2cdc77f8f01139a274c38884e1090e27140f549f79c122cec6ef89d79bce272e21b893e938b03c423b49c3930a2d024dec2db080926ce0db8b3d13662c044d28999168626f44e182311675270e43a83ee937b2d044c28b3e93672d040db89250346) (ReplayFast.packedGroup 6 0x2c044c28b3f08ce22ac2488197105a01ec4b08249134223cc2cc8b7f068901fe5a0805100ae06044168b3b132a2d24052807f08b611742158985167d05ce5a0805100ae06044168b3b132a2d240528b3500fe116c22e842b130a2cfa03fcb4100a2015c0c0882d0a0e2c0459d8995169202940cb81f108ea091c0e1407b9602113c21785630492072202bcb411632029404f8b4509fe02940288b411412243403f86690cd62fec338866f166a069c2278b3b02e6158c12e835506321234462839b12d212942a58265121a2d045048b45089e13fc1aa88c5073605cc2b1848d166a0c6412e8985167e065c15e87830eda2aa41a48869068a07141b1818d00ae01ec29987fe84cb254c2f8826480ff01444868b41141202941358997132a01fc5a48b3b168a113c27f8b4104c60d5413488c50f0a1e1c1bc426b814a2bf45a48b45032e2c045cb426581b20d8a131c5810abd094e34f88030b690856180835883e302945a381970a0e2d840428abd167d07265808afd157a0b3a0c0cafd16922c040e440a580a22cdc44186f714b62d0405281f10e5611dc3d0876703022cdc44186f714b60b344c9895b04290606129872b168e2af459f8b3b16822d142278181166a26543dd897c84a72d240d387c90cde1aba10ac8330d5d06065a2844f030205cc2838085056e2c920f8c0a5168e014459b88830dee296c54c8b41141224344cb81a70e560f142188477168a1db427f844f12a623141aa8b3a834f2d243e48478814b2d1c0288b3711061bdc52d8a9916822fec57e8b0116921d3439583c5008e11dc3d0876d0ece069c05282cd1326062c4ad836d03762cec345813f168e141c02e8b2502da2d941b9845b10ad029655e8b3f014a2cea0d3cb49141226144868431167e0e0c5a2836d089e1eec59d413f966a283446f40a596922d1c5a2844f10a21f8c309405180a22d1a040cb3b02e60f4a028cb4100a226545a44051834e2d14028844f03e217a427f8b3b02e6158c246808106de2952040cb3b0632158c0b9819709fe1cfc32f80a3014a16ac09f882e80ff1aa43bc877b070501460288b3a80ab11ec26b4051834e07c402881a7168a13fc227835503e208c42b18173064620ac15b808104ca1542028c231168a13fc227856302e6123412e8319166e20ac02a832300fe1cac0c68051040a1e84159847b02360c9c131853283e32d0410a8b3b166a069c5a2844f03e221140cb84eb09b22c8459f88750c8d08564ca8b4883e32cec0f88b3f130a2d020f8c1a7166e2d040f887310e660da20f8cb3711062cd45a281f1168a06c40d487fe83e306fc2c2858106c907262c98456834f2d044ca8b491096027c42581a703922cec5a0899516922af459f8331010a0adc13541c9968226545a4884b013e069c4258b3b166e2cd45a081c90e621ccc1b441c9968226545a4844f157a2cfc3dd836b039210cc2c2897c83932d044ca8b49089e2cdc55e8b3f0f76158c0b9833108421bdc44186690d8a0dac28381b103520adc32f8301112e0d64565857f0afa13041ca853f1026079444f88b100aa1ff439a83a304a60104023887f048606343f38a9715220854152807f0c6214740e441a790962d044ca8b49013e212c0d381f104d50a3e4c389b884d72cdc3958b41132a2d242838b37157a2cfc59d841706d610742c0858509ae11ec04285e90dee220c2cd82cd0ece1e841348b25106605b417641f1834e17a44258b37157a2cfc5a08995169206a418081a108421bdc441836b1676105c04282b7066a19d40f88b37157a2cfc2108b41132a2d2459d8085056e0cd400081ad0342220c2c284c107421f9c16687670b9507c61b58b370a0e2a5443f83af0f55069e59d8b350cd2212c59b8abd167e220c1b58507168226545a481f1078e1e9c2b785810d960b0c0538b1708b6085c0d341f1966e2d0447981f1166a283437b888310960dac283899516922c042a1821312f2112439584cb04d6166c09486290ec600aa0f8cb37035a2cd40d0897d16822cd442688f3167606b459b81a10cd22834441884b06d6141c5808af907e207c42658435154a07bc50e80a704660a3c52085690892214c3b1898c90a72a7c159484b96820b3450488f906d1211648c8a5490371ed40e342959676158c32383eb167608c4180868902da098c14a453194ea26145808531167d044e0898b42902f342459a82a312751ece1a080888e3b015c3a543f187e21c722d2c45d1271012e025898689b32c0426c44a592d2259c2a584a4857b2be415e41dd89d207722a1c5a50a851a4638086908283062c34f884a827f06242498141027d1cd654682e8882b1cd43d984148daf347c36b8d1c900b3a9c52f86428fbf012442147d79d3a3abc11342a39bea0a8c6f940238046008427d47b58172037c44847af81fe040c448401b8032006c27d471d88ae2d244ca8b408c87104453f82408a87115c5a48995168110564738222830f2cfc11e8301030d083659f820d0a86192404a841508050af64f582bc825704ac599462b81ee02e422846138302197a2e5c83304d116c6022842106822dc45e089a688af2d1c5a0898516822ccc59d8b3f0be216c422d845d0bda2cd4042883f08ae124a2d8cb3b167e265443a854d0a7916ae02a8ab08b272cec5a085ab0f0a0fc42c98563168e113c11883f88b57)) (q (ReplayFast.packedGroup 6 0x261474d8b3f1dba177c100892108aa10242088f83081a0a3c0c8447987ce2d1a04acb490b0a3d447c180951e2224f2232c41707aa2d242c08b468897112c5a3445f9676377c21b840d147d115e0858348867b13841b5833d07920ea2222cb41088a105c59e8b0114ea2cca021c3cf0085112e27e890a888b105c2228b490b022d1a222c99516810b56395892505a910fe31483be882f2cec21f8b49082e2d0c5a3894d07da075c221855506d6041c0a5844b0052229a21fc9951681105e5a08985167d013e027818c881b363c206407b99e2105c5994043808601ea21dccf110c22cca217c4650055105e59a8d070f9e180a0ebc1d7130a2d02130c4ad10ce098220ac72b04b9103659b8d7b06f6171a203caa50e9110064e4818a869f0d3c59e43df87d60fb43fb41d783ae2d1a183c87106c1075e1ef8b4903ae08c459d41d783ae100459f83df1692153443a8b45168223cc50488f9169207e42b4898d060e0da2200cb3f07be2d2459d88750c8d0f9668483e18c9a22ac1eb43df932a2d021ebc6290d661a121bacf5706e90f16228870c875b147c36b81c6873b2cdc22881c709ea231a194c3730c7211fc7b142ff875a0f7a0ebcb3f168615541eb8b4903ae054c0838b4683af2d1c678846d1b92042c1cb87f306922ccc59f8b43073a08cc1eb83c5166e0f84749824f06f637446c78d7b173a10fc5a48f511dba3a9c78883e50b022c041f38e09065e28946ef809b0652297c1bc87d7102e075c7768ee10bf217dc1b1836505fe181c4498f551f0602521f8c617064d0f965a18341169213840e484430da60dc401484d287c32d1c43a83ef160229d45a043c587ae2cfc1e28b4687af26545a0439d967e2ccc1ce8b4716922d0c2218201166e0f1439583d70b0a160446643d796862d241a084e103922d0c5a48443167625344ed83ed005222a21e2cb431692110c1a084e103922cf42c08ad514320fb40db88a88773200430384190a7217da1cec99516810e5e236891e86db011444742a98a4e1fca14ac3cf12fd09965a384df15c9094e1eb8256842b377c3f682a9171108464ca887516b1083650789710801082e0288b4716762cf41228922840f2d1c2c08b47037f06b40df41d79502226429b875480a32d044c28050812b3d441088b4280a301445a18b41012a09945a3419186c6224c7798365114a262c31c83c506563dd412c8a8305da000c1cb409584a6025459b805116862d1c0cb85070c0902560288b43167e094c59b81d7012a2d045348b41132a094c59a805116862cfc59b8b47032e2d2459d8191010a1dda0ebc919121a2dc204ac05116862d1404a843b168d02565a08995169208543348b4504a62cdc59f80511686025401f820b168e065c27184d90b522cec43a8b590add02561298b3700a22cfc5a28b49003a2d0c2a38b41042a19a45a384ff032e138c0ed84d9040e025426b8295123215fc43a8b7908460ee4206820d02a6075a10acb4500a22d0c10a843b168d085610a8995168108560288b43167e2d242a38253166e2d1c271821516922d141298b37168e065c0288b4309c6136459f8b41166a29d4440421596e21ecc1a0836f080e08540c4425384a626545a0425380a22d0c59f8b4707c2094c27087b316762d24441836d160216041e3436d96922cfc5a1844309c20d0441389da84a72d041f08669168e2d241b68b010b02265c4c9825286db2cec5a3805116862cfc43a894c84230db4108845f05da0e7412c43e1966a2d240288b43168e110c59f83e109c20d042f4882706010f8602881b316850f5e3d68b8e87a70bb412c43c586c63bcc4498365075d020607e87ad01010ebe31a88a513fd0e761ce83ab8c720dcc1d68f60872f200422f8f5504210e0e7aa836c86f33a9c30f8a7f0bb90a6614c863686eb0a647b64373907a18da1b6c83d1ed90d9677c8f0a86c73bdc31343598a2218321aac6090c190d2628885b68017002c2db43478c1216da195cfa50bfd0c8e7d2860085db3e941f242cf95fa2d2206cc88901b100ae224802a858f220c35042a595762d2214ac19715c501960328b3e8237046c5a3426b87c22d0a132c4431209033e0678b3484c71c7c59f40b18162111212ec951167907c64ca839683bb10ec3ca41db8afa07720e5c5911679013e1ba804e8393217c5a141c389422cea0d3c873168d050e11e81428187044406141a5847a0b1a099c9250265044612b84b681b3044406c8519092905ce20a898282830f5c4aa40a58ca60502040c1a5144501fe204862480f713bc1d54057868e1e244ae4051968e02945a08057132a0b344c98b4910662cec131807b03022d044c28b4100a2029402b899516922cec03d807f166a020422d845d0856261459f408182e62d04028805700fe2cec0528995169202044c28b4081032cd43ac8081089e0c6414a8b3e82e7098c59f808502e6265c5a08993059a20cc15e86a90316119c13485c116f222743b38785115a1dfc3c389e10d1e1af449b89291262072c5aa817f15a60cac38981db033106063b0836882e7141c0c88373121101fe4c9882d132e12ca03dcb3b1682014402b8993059a20cc4ca8b49014a065c15e8afb030220b403d8173141a22ac03f84cb12ee069c2248aa2834f2d040528057132a2d2459d807f00a2264c1668833030205cc50684cb0c5e) (ReplayFast.packedGroup 6 0x341c354cabf09e6161c2c98a528d4f2d242c08443129a0fac1f687f7114d1a865a482450b020fba2e6cb370b9a1e7437f861e8d27292c12a461f8c3e2cda301cb4706be14c43014685872e363c26286848d1f3bb4207461b969216041728ad50472186a163c5cd058d1a2e5a4844f0f751a1628e878d140119be166868306d119965a4824510a118963128b468ca72cd45098a648c6f2d242a68239149d18c668386988b0f2d1c5a28f6108fe161a313cedd081d16be3cc86f701ee037c34387010b5e199c54c86930fb21b9c1b4462589fa2d82311c24f081d074633381d08c3f173455645fd81620da2207c5dd0bf90c0e207833f0605186e1ef82d2875f1a646c78b371af60dec5258a008417082c1d78b4886bb0d745a346159682261459f46138e0229dc3cc8868892b08ac5a08b47033e125415a460d85c6067c40e81e881c31c1c070460983ca160a303c54316820a041b445b9968e0dac59981c50c320ba42dc43ef90ea0fba2fecabf048217f20d0cb37163a131c0d0820c80bf1fbc343887100bd043e59a8b330d6a2d0430a862f021d180e2e3858686ef110c45342b5967a0b8c0cf88ba80971fdc1bb402380461ebc15a804a84532ccc4f382288c0316ac2d682ff0e490d967798365114a0b2c400829911f60f4a2ffc44914561b52192c30b03d21e5c4834125824a0c922fec70d0b0d17ee4c585aa85ff0bfc7a8400b84a6002a2fcc1fb0015094e129852682b7056c29345df881e0cfc37d425584b6272c3538254856b008c00d82b48a5b14b40ef8300858b3bb416245318e1a12cc2ab85de858b14c42598ef3058917d625787b68013282c004459181721992031cb3f0cba0c0459f8341074e0194174405380a6018c14b43599bbe2cec21b8358825b2cd450a812c849b09345994281941223e2114c659045109361268280839f363c6788b9d072e0b6c38b8d8f19e22e741cb8ddf1666234c16d81cf0a39092e2048abf04823bfc780841904960b6a21fcb350d6610fa28bc9350aed0ae615c89030b210ee675383b8846f145c5f282368a872d142a18b3b168e17d443a8646894f262c31c832b04b20bb42d585ad1eea1cbc25387248bef25bc3ff45f5967e26145a043d38b560c8c1e945df9dba280a2bcc48905622642087c10f0af116de59b8711165e06622c3c8a5059618d419585b70b0d172e39285ac8a4b3ddc29245c79dda1642130c25b04c105ce23680810a420d24088824f144a177455f84091dfe3c0420c824113a605ca2dbc98b0b560bb2129c46d04a60e5a0adc6991736056a2d6cf7d0c3514967be852486473dec19145ab9ef6186a2d2cf550bf9164e74e85de86573e0c195436395020d8a2c8c5f506c5102620483628b0b2a0431142b98bea1892088c111057115c650882b888c7118c2fd455f88c63b8a298ca1f1dc513d627a8b44892b08ac24a43e987d214c219ec33d103d0d9e23e88e2844b1604112428f89fa0a3a10acae106cd02d610a8b3a816302d40584555802e16921bcc28d06f106ae51281ab06f10ece59b872b13de278c5aa83b315220aca13bcb370cb209da29fc1b50fee03342d64429968e2d0c453802913b509de2e18429109d05361578b0f029a09da29cc3ed136908a629f8b32844b113c29c41cf969a153a0e6cda31b4a089411440a5931202920bac1cf039a05d22a8cd8f0515152e0da88a68a672254299447b96662cdc44a86f7096a13040e38451079e231c378847b0fbd150e5a08995169114fe2e186ce810302041cb453986d61e7a299c79d0b921d5a295c5c9061d147e5808a74831f33c45998b351a0e1f3c278416782ce063a28ec1111bcd14666788b330e360b6a288c34512e50b46327874105a112de4008aff096d13fe3da845089eb2a9447989bb0e0211244d0898c89df14fc2ae81f889831c6459b42ff85fe3d3a25bc5f916ad12ce51d8364831f05340c744a584e6100c53883fe89431e5c4a3449585c60b0c2b84457966a283436c43af932a2d02147c311137509ae22d845d0fee083659e80cd0e05064617c888b1175048624a812116862cdc0a9819083930a0c04d419196922d0c5a384431012128459f4121968612540908b3b10ea1ab2090cac916862cfc1a08edd167610dc678846d1b92042c1568ddf1e223d845a28495169215241478f5108ae2ccc5a38f8303921294270844304d623942c28b3d1c1211545a08eed1af628942988257051a3a4c6e885dd1bce102449f824106c606444498ee107ce2cec21b8ddf1b92095c6e88de7127e3a6c59a8d09041a14ac4c384f10242147c1d744a596922d1c2c081c996860d045a48b47162a1384221837106de072415244a1930a2d02182c3051679089e59e80cd0e9d08366848b35143e089c01186f90506083224ac995168108366e48b3b1bbe10dc106898688cb3424278403786b600da222cdc91af6030c22243af9dda2d047a88b4302aa0eba222c93f160510f600d881a85370a6c57b441791722c42151cdc91a120a8a1d7c70d142e0eba151c0fd1ba2379c49f82a2881b2d1c1b58b14851f2d0c1ea8b490a920a3c21e8b3b046221d4565428f968e11147498cf108da372422b810b072e1fcc12784651c1228942ee8f61168a105c1ea8b490b0a2d0c2a481d70ab637447a884e117aa3c4459d8ddf086e379c5a08eed127e))))) (q (q (q (ReplayFast.packedGroup 6 0x25f439d83b709a9028e0e8836b167e011459183b7158901b659f81d106d6016c59b86bf066a01145918421132a2d240ed88bf010a1d6421586a50cbe05dc05a857f06da0c2417982bb1076028c153806d052d02d619a8b49166e1d6432f8177010a124c35283cd0796076c022836b159e22dc28187bd07ea0fec155405b804e2cf459f842103a20dac4ca8b4911060bac20b857f0afa2f541e38b35010a016c02284eb0d7e1d645918335079a197c352817706da046418482f30442028c26b83b10219016e59f8421132a2d2402d809901b9016e7498027167a016c70480511b1e220c1758417078e34240ad8b9b016a28942ee8b3f08420744170899516922f5476e82f0844313ac247873504410bc659e8b43059a11fc7a78e091b1e220c1e38d0902b62e6c05a8a251d2609bc1208d7b14961a64788836b1dda092c44982f1046e12cc1098ef3114a0dcc195825905da16ac1c18f611e22200411982cd11061cac56583150b7e0da2178cb3d1c12220c1e38d0902b62e6c05a8a251d2609043958b49119a255c28b82130c8e3d8211bc517046e255a175c027167a2cfc21081d106d60b844ca8b4910ca220c395894d16860b3417584eb0d7e090c19a82f108ba10ac59a866906961f1c40842f1804e2cf40288b43059a1cac5a48acd1612122c34d8747010a2cd4455878f0bce0da2175c027167a0b840288b3f084226544a688830e56016c7498d8f1c1235ec0f08ba90a4e1fcc51285dd05d611241bb8b3f084207441b5899516920bac22e845b010a20fc249803b084e12f417883a286ef2cd468388ab06962d9c7888eed1dba009c59e80511c1209bc1208d8f1af6292c7a78b49167e092c44985d104c61f8445282430e1a1bbc22842f1879a2d2421083bd05f602642b0855d10da046417843159dfe0fd41ce42eb967e26545a4854d0a790b865a08b3f132a2d243238b4483a3074459f842105c22d2404c80dc85570aac17982ba83a32d040e88b43004e2cf4166828106d10b864ca8b4083a32d1c5a28b3f03a2191c5a442bf967a25f439b873906d108de42a8368842f1f141b442139dda2d047a78b4309663bcc452820b894e262c7b9832907a507464ca8b40830b29e45a440cf966a1aec067417789de2d22098c377168d03a638684ff0a61039e59b86f7112a10fc25a85b6814f2cd43348916811f28342f68aa511e626244af4027968226542058b47004e1a2c59d402796922d1c0c2840b02622d14354836b0d5a0b3459d8245011e2d245a380270c5604c420586a906d61ab459d824516821e5c0538131168a0b340d78368814f124c10b80a70f4d023e59b8177011e2d02013cb490262102c0c28b450d522d1c1b586ad059a2cec122862b1682023c33488ab0e56283443288830f2e160421083f90ac2157401387f50cda0ed427384df0ff60afc43f82b30ed21b7c4a4867b01cd009e5a08185041604c45a28b4716921604354840b06d61ab43158b3b048a26840748a0d0e562d144558b6706d619a40d7860f004e17c433684cb092208dc317868703321a3446e40e981d206d450c40e99682061410581310e562d143158b4908161aa45a3836b0d5a2cec122858113420fe42ae856110ca220c210847504262c2c27384df0ff621fc506872b0f2e2d1445586690bda033c09683b70782252433d850901d20b840e8843907ee1eaa047c797168e160421082eb008a236c04781af06d1023e249808f042e0ebc18a462b9676102c5a386a90c561a9a356c3b916751aa65a2820b030a04c41a88b4105020da2353cb49010a124c12285810a1a005c36946a181620da2315c0590c1d16b65a48b470b02110c453894d07d61fda1dccb4716922d0c22183b8830b2cd42058b49168e16b459d80850132153428683eb030917363508b468b5f2cdc6bd88ee8b5b26145a0423b8f461e3c11d87a48a972afc529858688172d7459f413182622d1a1d7cb5101dd09be6ef8b3b075e272a098c1311d2605141058b490a96116c22e85ad167616bc68386991b1e056c3f98581018a09bc59b837b1af6292c1368e0b05b609142278b4508862d0c23f8f611e9e3c445a08eed154a13d42e687f9130a3b7420784510f3a102c1a945cd9692152c22d845d1676160412288c88b5f16043a9820c8b5b2cfc4c28b408a972d045a4858102bd0ee65a485811686152c214430385da16ac47d88010c560ee210cc2ed0b5616b423f8f630e4904c64868b490b0204c459b819f0432116c22e81e316c508660988219166e2d242c088da843304c459b8a85167e2d2459d868b02ee2d1459a86e1168104c65428edd167e2d242c08e0b1e22082c6c7837b16761a2c5a2830306d6156c3538b431e9e2a645a08eed0262112422d845d11b203141378d7b098207846798ba904a6002c5ce8571144a08646ef82db0bc61ab43fc87f70b9a021459a8d070b5e1b0422886a88d5b2d2412288c886072a1459f8b3b0d162d145a4824510ca16043508b4315322d043708a0911e62cd41cd80c1061a05dc4978a3d070d04c61058b3f06d61a9c5a18eed169216047a7837b1c163c446c788db1af613040f08cf31752094c5ce8571144a377c16d8131036e06d450c41319c16002c10c85e31692160446d8d7b167e09141fc855d0ac2156c1b5868b1dba084c269885d09ee139c18683030262) (q (ReplayFast.packedGroup 6 0x7f60db84bd036a24ca0e8cb4706d607442698b470276117422d854316822cec29c820d09260b340d7836883a32d1c09d854d047206dc0da8301116e14e459d41cb8e7a180a0c2cb47088604c41ef8184838b2b1c09d41a596822d2c2a1418189a61c0c065849282ff04ec20b8b4716822d0c221815e82b3105c5a0844902bd04ee1448b4082572d0459980f70b21044e07a8a99058d03b67a78b431d4e201438688a50e7a280c779880107060ca419582190145007600e8b3a80fb164c20889350a2e016e2e384b303a100765a3801d130a2d0200ecb41004e2cf408987c5003a2cd4334805b082e060202dc01d166a283459f8027167a016c08987c50f9208cc334805110a22d141b487390f3601f42f3813b154a142c0764113968226140138b3d003a2cd4455866906862cdc0898b3f0256110c1ea804d082e1d8448e83691681013636d81a3009904ae0138b3d00b62d0c59f8051003a044c5a08b3d166a22ac3348343166e24343d3862f0256056420b8249168a2a9408688f30e7229220accb3d0cd21d8448e836882572cf457e899b09a1044e08989851681044e59f801d166a009c59e80510bda284c33488ab1682029c5a28563089e044c11987c918220fe41ca899314c5044e0138b3d00a2007459a8b41014e2d1459f811315fa2402089cb3d0cd21d8448e8368803b00745a040b192862cf200ec01d130a2cfa00ec027167a007439b873906d1010e1fc82f5013215340d2401d8162044c00e84170eb20214249817e803b044c0588759004e2cf400e82690ce204ac0868985008504ae05881130eb217dc5a24113804e2cf40898159082e2bf40958875129905660138b3d00a2016c08982810162007415d810d1686110c271815910ea191a0acc1590f8a0da20accb3d04d219ac4868a0911e60e6c4b18aa5050200240e5887d05f2221c1c4894515b60da438387930baa05641bf81c50bc904ae1408b43059a0da2089cb4510ea191a086c2cd06d102c60588985167d02c600e8027167a2cdc395888303961f143e4805b016221d44c9894d10660e52058cb3d168602c41b4401d968200744c28b3e80ef0a1c095401d96823bb44c2801c8053156c1af401d9dba007401480770eb2010e5a184e30a8e110c210836b068207ac22a804302260c04230402980ee2d0c2a384431ea200740428247004e382459e80511b1e22ac6848699055228945cd861d04de178c086841715fa2bbc1f58029048504367888f51004e2cf402888ab1a122e6c70486990c3a363c1548a2504de178c02d8c0d046a2d0c15d8ae712ae07f40868f6080533d8401488508487009c59e80511b1e016c11a8f1103fa0fa44ab410d89fa2d0c221810d09c21aac19888790c0907f62c9805b0a6e24345528a0911e6190c1b18a311126114438688a513160eac19580a305da16ac25884e106d60d0414a4077804e01dc20b824700b6007404281fd0eb2124c0bf41fd967a0b3435041a58da6051c13d81a4809b01344ed417f808a13ac210836b0d36136c1db885881db243450483450b3101de0138b3d181a01dc12340d98afe140c0fe40a989fa0dac41a4077804e2cf4166805b132620cc4868a0913be15b41b4401d803a2d0201fcd8f0b5d00e63388848803b00744c28b3e803b009c59e805b048e227455288f3105a1df44868a090736258c4b2801d00722d0c07688ab07d226142a38085088625a42f8828103ca24ac43a836915de07045bc866b01b205fc5a184e306721264235869711c202a418e818d007e01da0bfc74b031103b641687650502303459b888308ee1bac1b44039857a05fc47b401d804e2cf402d889d115a091c552882d0efa243450488f30736258c4b282431686113c15582bf003a2bb4170831d017e00e41f482f501d90b860138b3d00b6091c2fb82aa857f261459f42438d8a0af41f18242855720b43b28281181a2cdc44184770dd60da2123c2ab168100a6123865f0052189215dcb3d111a11644898910849313f4227885104922b12155c98510ea2cfc3238b44816b0c8c29280b481bb090406e42a783d601bc18040dd8e7a1c3450188a51de6037214cc237166d037640080dc825718d44d8812a844315dc110405b90ea016a13fc65f07dd0966749857709663bcc45282cb0c6a0cac18180a2848705fc3a8405b80b62cea11dcb4708ba12e2110c3d9114a0b2c03682ff06c9002657d800884171b1453740dd859623ec14c80dc83b70b34140836883a3224c45286350257262c06ec32b01b9046625b8b40821b00a421340dd8b5602d617680a384fe105c12c40758bba2894154406d8e1a22944c5820b0c723bcc1958a0304b2006c3da82ed13f616aa02dcb41130a2d1c5a0802700da2cd402d8417057d016e0138b3d00b601b459a81d1166e0dac59f804516460f4417085b116860b3403a87c7011d01d60138b3d167e07441b5805b166e011459184eb00ea1cec1db84d480eb2cfc0e8805b166e0dac0228b23004e2cf40368b3511560b844ca8b49014602d457c8743141a19a41e885b116860b340e5861100ea06ec047407585f2009c59e8051166a22ac59b836b008a2c8c1e886bf066a090c2d88b4309d6108435281e700ea16a418881c5025608ec10f83bf11d616f44d783fc816b009c59e8b3f03a20dac02d8b3700da2cd40228b2309d6) (ReplayFast.packedGroup 6 0x13ac0be844909a6068c180854d15dd05f62a18b41033223ac5a3813b082e001c57e8b3b02fe23d40d2856902fa236449689a9043505f6003813b000a2d1c20b8b3b0a862ccc47a84eb06d62d044c78aa5141228a45c8848902f20e4a0bdccf1013e363c1298397098a15c40058a25051a260c2f1854308fe2bc40b0c8f51ec2156c7498f1100f904ce003813b082e23d45a3836b16822ccc59a864f16760914003813b1676105c5a3836b15fa01bc0bf817d16662cd43278543000e04ec5a08a0d15f22bec455821f0b06105c47a8b4709d60dac492886b10c61b1c09984d5132e05841478a5111e206640d2877111aa2b6c26586df0b2e26bc0bd86b682fb001c09d8b4116662cd432788ab0b062d1c1b584170a862cec57e806f141a23d4275823102fa0b0c47f890f0cde112452889bb131e05e40cc81a5000a15a4244880705221d2c2f884ca82fb001c09d8b41167608c45a3841715fa0dac03788f509ea001c5998b350c9e04ec04f8b4706d6105c2a18b4116762bf40378235048e0b34455858315f62be447a81a515b605f41b44247968e04ec20b80070a862d0459a8b3b15fa05fc1b5806f059a2ccc3278a0d15f22bec455821f0b0623d412388ff121e265c22489bb0b2e06640d288d50ad22dcc0c54247800e04ec2a18b41166a2cec5998b47082e2bf40bf836b00de0b343278a0d15f22bec455821f0b0618443e382350b2e091c37a819902ca023a123c00702762d1c20b8b3b02fe1f842d04245967a1b7412288ff121e18345a18449137607942c181a50ad207c20bdc17b0b79090e5a0854316661a0c086417d966a22ac5a0854316661e6c2f386b702fa0c7a11ac00702762ccc59a86110f8e150c59d8231168e105c57e836b00de08ec224868d035e1b4a0bfc443009905a6279807c800f2d040038985167d039e07f80f716822ccc25f8a2080ef2d042a18a2f06d100d62fe8b40804b03d4295400782762cdc5a38865006a2cf45fd8afd1666225420b836b1682150c3958b3b00de039c5a3836b082e04ec01280351c122cdc678846d1af6095c29087f3144a18745998b3d15fa2cec03784c11d2617743958b4108f6150c16688651bbe0dec57d8bfb02d203dc07f80070a46342403b84ed0f820da203bc55b168e3bb4749843719e235ec28e893f0ae616141b5813b02623d3c2198f610a8601bc23f84d50a0e363c279807682d300d459b8b3b168e2cf457e813b06d6105c012854300de0b344328b330e562d040b484ed0f820da20b4c13b166e2d1c4328b33112a2cf439584b50a860dac59d806f0d0e08c421984c11682135407084d306220a3c0d2845b08ba163c0cc856902f20014403882b001a0a7414f848905d20f72073cb35141a0d2c3e3817f09da13843e080e70d1a1f840b4417f968e2cdc59e872b166604ec59a8b41141a10fc44a8865096a05fa0e2cb371682150c59981a5013a1e64478840082ff2d1c59d8b3d166604ec1188851112a0d2c3e3854306d601bc166886516821f843ed80e10c2605640cc84430a2a023a012cb47004a13847a7813b166e21945998035167a1cac27687c1112a0dac20b8afd167601bc58d84bd09be139c7048cf108da35ec12b85210fe6289430e84c11d2617745a0847b0a8611fc25a8ddf06f62bec5fd855b0462153448085410a76268429a8f611dda15841f683eb0bb62a246c78b9d065e15cc2c2807709e634241a580070f8e1a340d24025882e00d459e8afd17f6038409d8b4706d61c147b08e09166e33c42368d7b04ae14843f98a250c3a2ccc59d806f09823a4c2ee872b168211ec2a1847f1bbe0dec57d855b1dda009407b80ff0a46071422d84431e9e001c6848283065e15cc2c2817f1b1e13cc03b41c5806a2cec59e8afd02761534118841710ea14d2012cb3716762d1c09d823106d61c14599806f09822cf43958b410a86219444a84b502b207142b48c1f100e009442183c9079e12244158179154a00aa0e2cb33166e225459e872b096a150c3438b4111e602720c9cf6119e235ec12b846d0c3a1774120807f112618d419580a305da16ac4c588a51dda1c320bfcb471dda0adc55e83ed1dba3c441208192800f2ccc30c8b3d166e22545a0834b0d6618a436487db000e16cc4e783b280ef3bb47498b41126a0d7c29880771de6280c4c28edc82b32d1c1b58b410a86136c4d0828f03490386224813b167608c42a688750a6901be5a38b430886138409883410a8e11a40378428806b18545a08b33006a2cd43278a0d087e071459b817f0dee056444a841702762d1c1b58543030a08d427683870b861724343863f0b2e1f843f589970c26066446a86e901c2062a11ac13b082e05640bf81c516822ccc01a8b350c9e283421f8b4704722cec42881fd19e235ec38d8b3706f6095c23685210ae209b46ef8eed06d606147a784c11d260d2412787cf1a0e1bdc44a84d309aa141c1478d8f0516086426387290e5a0da210ccf610a8611fc5a08b4708a2066418b8f110c4d07f62a68b370dee08e4599889516822d1c2a187f9036e06d425a8301100e1a1c45b8569013a06ec0d288f10e021e6430989c90fb61c3a01ac61502fe2ccc0e28b370dee225420b813b168e08642768387009207f409d8b47046a116c22e80cd006a124c29c8b3a846b105c0af8b40843307140bf841703a1))) (q (q (ReplayFast.packedGroup 6 0x151c1a0889d16822ccc41c854300122d1c275865b06d62de421186c30cba0e842c781790efa1ea435e830111e20c1a052cb4706d62d042a18a091312159c2f5859907a22c8a04ac00716820254052813b168e068c0cd83010a862ccc2c08007016208cc361813b168e2cec5ea83d51682150c2a68aa511e60c1a052c98916f102567a7813b168e2f54275836b09ae26245a384fd1ec20c44003813b0b0214046848b350a8611fc678846d16660d647048e930732027c1cb8d8f055228942ee8ddf16763c441ea855b16822de4361858f0eba1df46d28095109e03cc6be8679039e347c0b4409586d22d02029c053130a2d02029cb3b00a62d0439b873906d1014e09d8b330cb62214003856f001623d45a3836b168200d436e88ff092a243c5a18449021a26ec0d2856903e100d60038b33110a196c76e8b41128202c42b287c50f8e227401a8053168e04ec599865b110a001c2b7836b0476068c2a1806f16820024361809508921b4a04acb470346150c09d8b41100e2a94287405393122de201ac007166602c43e287c713122d1c1b5813b1666196c4428007128201bc2758475089223d45a084d50622159405887c50f8e140415d817f1e9e22746848e090a8600245bc86c30b1e1d743be8da5006a35f40bd8d1f0cf203cc1b4400b9682002c4c28b3e80172d044c2813b166e2d1c432800b1e2216047048bd507aa33c42368d7b04ae1484599865b110a001c1b58b411dba1cac23c846f01621fcc1ca82bb0c3a342411987c5144a3a4c2ee805319e235ec12b846d02762d1c00585811c12001c59b872b1666221432d861d0a421fcc5128b4105763a4c2ee80b10f8a08cc23c8d09166a2cec2a18865096a0e2c1ca8edd1e222f541ea836b08f61a1c02c8d8f04de090414c807f096622940478f4f1dda0d941088f6080a72d0c7a884e10682151c4708eed012a2d1c5a184e103d6151c1a08b3706d61e1c3b38785101e17643c8820303620e841d282a700a60e1204acd8f04de2e741208299049612cc7798893114a025420c800305d21f7c52b408f9e220f5444983730656028c17685ab070620047768ef280b3001c59b872b1666221459d813b168e0dac5a085430a0e1e1c3b3877f0566272402a85b5036207bc0d4800111e206241968320806b2ccc0528b4080172d0401a800b130a2d0201ac985167d002e5a0800b02be2cdc3958b33110a2cec047800b027614e45a3836b1682116c22184930fee2d0c02c885b132a01243fd81d0801704ec599865b110a001c59b872b167615bc2a18b4710ca12d41c58edd06d62d0470480b1128214042b287c50f8e01bc4288d09006a11ec3438e9301c22d04005877f0f0e04a2070c26f01c233c46bd825708da382429087f3144a2d1c59d885108863d3c788819281c3268407081c4825311242c740a593260292047cb41130a2ccc59a87cf1af633c423682570a42341c088871b06922cdc32d8885000e04ec5a3836b1682150c76e8f11011e3c4476e8b33166a1f3c6bd8cf108da095c2908d0702221c6c09d8b37168e21941a48885000e0dac5a085430892110c2278b431e9e3d8423f8995078e043459d837b0e561564260847b03fa1a1c6ef826d1d261f841468eed0b42103c4058550811f289c59d8ddf0016363c1e3810d06f6203435684c108f606143dd838b04da0a2c7498f4f1dda3d84311400b82762cdc5a3886506d6252c3f18301168e289c59b8b33110a001c09d836b0a86103428386e303062d0c54a87c709ca1f04094868d0809001e09d8b41168e2ccc20b80070016023c59e819f14b2055c519865103ca115a047cb41130a33c4003813b013e0e5c6c78b41001602e407f854301ee0aa459d841717f6044c24a8e09144a11b430e8afd1bbe23d47b08b471666148c3f88451167e3b740bf808f1e9e11fc1668f1102663a4c03a8eed157e224c31a832b01460bb42d5898b114a1c34120893f07ca1a12099cb33110a18645a089ed0b8a0da2089cb4116662cd445584568017002c59f8985168104365a08b33166a1934297400b800e04ec5a3813314b2023c00589851681023e57e813b082e2d1c1b5806f1675002e0998007082e002c24a8b3a80173b745a085430016150c003813b013e0b345fd8b3316822834455810d0bc21ad4358862f011e1ce41b4408f8bc22d042a1831f026e023a086c54316820b34086873906d1043609d8417000e150c5a08b3b059a2fec59988f5046218443e38243021a2d1c2a1836b08921a3456285e7076e26244608b22821b13d42a18199000e04ec59d8b470d0e105c57e817f021a1f1c2a182cd16820594047410d8fc21f742eb400b9a1205f40868cf1000e04ec04f8d8f04a61c841cb8b330dae13142b8800b1c12289414680f50a8611fc57d8af915fa105c47a8f6116822d1c395853302260cbc59d8a911d26178c0bf82411e223d3c476889d0cc601fc44986350656028c17685ab13162294776870c821b35f40b087390219058667880070276027c6c782530e420e5c59986d7098a15c40058e09144a0a344c185e30a8611fc5fd8afd082e2d045a38b3b1bbe05fc2798f4f02c21704086417d800e04ec20b8b4706d608ec2758b3b02fa086c22484d303460c042a68aee8437001c09d84170a8623d45a08aa5137505f65a3813b082e001c59d836b0476) (ReplayFast.packedGroup 6 0x3d3c11c837b000233c42368d7b04ae14841a48b4114123a9c5a381ad037e3d8427a8b3b0fda0c2c03b8b4100022d0c2a18281059a0da203bce0b13aa0e44512826706f225b42aa8f111dda26547058cf104ae3a9c5a08b47166601dc21f8519012b22440e5408f96822d1c2c0828880f3163c43888d080ef0834065845b1431001e0008b410a862ccc59e8281000e105c02c400796762ccc3168b47000e21d44a64059842e02c2029cb47129a0fac1b8827e8017224422880dc800f2d0c5a0854300020a0459e82cd06d100065a08b4716660dac09d8007167a160411c8001044a29640ab81e90ca207942c186dd15d625645a18449051e115c0d2856903e100065a08053000e2cf4599800b02762d1c2c0864f166a185459b836b0a8606140988357036e06d432a830100022cec4da82c080a72614599800b0c9e2cd430a8d0916863d3c02c805300ee2cea005c00b130a2d02005c00702762d1c59e858100162d0459d8b3f0a7201940af4077800e382c6bd8b3301ee03fc2918cf108da18842908111144a2cfc02c8b4108a213047498b3d02763c4476e8b3706f608e45a3858106d614e403286cb1b1e3bb44c1817304821c344cf803480cb2cf42c0826a80b304ec59b8b4710ca2ccc44a8007167a16041b584c70b921e74492859d1616116c22e820d1675014e02c8b3b0276001c59e830d168e036459f85391e9e382c678846d0c4214841a48b3309823a4c1cc854308fe3c4476e8b3706f635ec11c858106d621447b08eed00a611242ff86cb07d6363c34a87f7173a13dc45d85710bbe2894137840e80b326545a04053968e04ec0038b3d0b0208e44288539061a150c3438b3706d62d040fe83910302032c31f84930fd6268430981a48017001c59e8b3f168e0dac5a08b3b00a62d045998b35141a10fc59f8007167a04ec11c8b470b020dac2a1800b16822cd45068b33166e225409d8b47000e2cf42c0836b0a86037c07a84c70b06043c2e489250e5a228c45e876f0eea1a3418784330d86163a005c00b088613840c281a714560562005cb3f16822ccc59a8a0d087e002c6c78b3b000e1f3c6838b3706f635ec7058cf100b213cc6ef405996822ccc59a8a0d087e001c7058d7b0f9e33c423686210a42341c0888a2509823a4c76e8b3706f62cfc0058d8f130609042b98f4f06920a342ee8b3b167a04ec5a382390b02145c49a84b30b8e3c444ca803480a726541dc403590a2161a005cf4f166613047498d7b166a1f3c678846d0c42148468381110692001c7058a25051a150c59e871b02762cdc5a3886506f622542c0836b0a0e06b436581bf12f21354224838705b617243e686870c7e3bb43f586130431001e0038b41130a2cfa003c007130a2d02003cb33110a196c0058b47027600d45ea80071682265c2c0805301621f1441c807700ca1ce41b44053968e04ec01a8f110b0238245ea8b411666196c005899701ee02e422880ff0a462214003855b19e211b42a18b371af6210412b8e930a420d241cc805300ee11fc05887f308f20dec3958b3b1bbe08cc5128d09072a1774141832f0ae601e459988850cb604ec5a38581166e1cac1ca889d000e02c4119854316820024005811317aa186402c87670d860acc19b8a97090101e66c784f3126a0d7c2e380951dba08dc05284b31ec222942b1808f1e9e13841a085470b7212740b5847300f21f0a052c55b06be171c7498f1107aa2d047768220812b26145a0407782762d1c5a184e10682151c47085b880a702cc05b8b28806b2d044c280531682002c59d8b330cb6001c089849501621f1401a873906d1014e0058b330cb62214003813b168e0dac5a08543166e21040298009167602544ca82cd030a02945a08b330cb6265c442854313ce08a42ca82d700ee13740c540a58cca3b747b0800b166e21047498cf108da35ec12b852106922d0405c80f70a8603fc02987f3049e0dec599888505861cac32d811302762cec29c80a502762d1c1b5850712961b2c0d6845b09aa0e3c57440a59b1e2e741368f111bbe11442918b4706d611fc4ca81851e9e3bb4207828b1a1222ac1eb4095827615345a38b43020e05442dc406396822ccc59a8a0d0991014e678846d1af6095c290834900162cdc4208e9302762d1c5a08b330cb603dc05c845101fe148c442800706d638241cc8f1101620dec3958941078e1fcc11987c51676377c2b2806f1a12289442882830bba3d84197857300a62cdc3958b4116661d9c4e4836880a7363c27989350052171c7768221130a3b72005cb410016261459f400b96822614599813b168e014c2c08007168202c43e387c51072002c5ea84eb0cb60dac0318b3302762d1c0298581000e2d0405887c50016019439c836880c72d0c0f5814f0292018c211898916f1016e2088a0300b50196599813b168e16040038b4101621f1c3e288390a86196c03280a50d190196003813b168e1604599865b0a022cd44428395113a07942a18edd168202c43e387c5107208cc59d857f0afa0f54004809501c2066c0d1830102ee0194211898916f1019609d8b470336068c1808547068213ac1b5864513020e8403281b9037a0f3439a87b7024a0932070cb3302762d1c59d83d5000e160405882330cb6150c5a080090f8a1f1c41c8885072a227404a8bd506d6181422583111312)) (q (ReplayFast.packedGroup 6 0x2c7407a40438462054402140c5818a2cf20d2c1a50149016607b805884332cf40a8861a825308ac0944181882a2cf20acc159030102561158094842f1364167421382a2286209dc57d0275036618d80d88423054431b420f8a622d02106c0010545060e23c81828407113c0a887ba804f009c44d41ef87da054433940b79b9202da051c1ef0145009e013800083fb00046e48cf108da042a0fcc54308fe02920f7c15105d904de0a8813680db0544036418582a2061205ac151016907ae0a8821281db054407640dd82a2037202dc15100b5002e0a8800a80fb054403e41df82a209620bbc15102ed076e0a886a683af054419541d582a20c8a0e8c1510549073e0a88850839705442e841c582a207e20dfc151120106e60a88b7c8357054452141a782a21b4a0cac151116d064e0a88806830711045a4418194562d220bfc1510a6905f60a8836082f711740ef417388da1fb41568397021601446e4416b81ee040c34841698a2e026a0a8c9951681053e0a78402824b20540924073966a22ac046407188420bd40a84061846201840388b37167a25d40394165803a000206dc66111be062a062c0db10ba06d4062404b967a0b940254163845a2b0a0b0c2fd0cd2193c3e98b3c82b72cdc1bd8d7b03c22ea46c780e104aa342424b8b9c80c3122417a867d00c105464678b84827713a42a240e581de1aec07240ff92e62cd2045c1630311019e59f83010591018e2b481f0806b00d44c28b40806b2cfc09d837b166e36946d182e30116019c5998b47168200040eb8151169208e42a685810c1a07940318569100e2cec37e80bb006a115c1dd406386f62cdc0528b4706d62d240ac8581121e08945a08da50e2e1c840d280ff02b62d245a385810ebe2cec24a803500c5056e47988f682b311245754151932a2d02033c067168226545a4406790ea2cfc013837b166e0b8c11c842100cd022e0a88b4080cf2cfc2a6809904c6100c04580670445054659f8875168a2d1c4ca8b490b0218da0a7c08b04c505264ca8b488277083c59b837a826f2d240c286651e9e3d84347412b84622cea07ac4c705f203d430482d8802b004400a8417185a2d242498b3b16822d2400b801104621b4c4c28b3e80f3115c261406585fa19a41694007826e33c423680011b92042c1a48b47026606b411c8b411666001c2c08ea71676377c1568495086e04a459b8d7b05f2095c37284ad06f204ec43a8985132e264c0af807906662cfc76e845b08ba01942498f4f019a0c9c34f81af04ca0da409586ed12da195c749413b932a2d0209bc137167e26145a04137826e2d1c01d84930b02057c5a04137804e026400380c105ca18f421080ef063a0cec5a0898510ea098a087c2fd0cd2075204ac2e5094223f2003c007132a2d02003c00716ba2cfa003cb47026e341c5cd8b3514262d1c2c08ea71e2201446e4823902160d242f68b3b1bbe0ab421b83250cca35ec5a28f6116823bb407e80b908fe29a4218812909ea1b941bc89191d260b942d6896d021e063c0038f4f147e025209bcb3b0266009c172809913a2341c34c8d8f02b637243f9854d166a16047538f110cca2d147b0847f086e1c2c5a08eed09f61b840538e931bbe382c2e686e50356289449f8f4f12da072a099c00103ad04ae11c85810a9a1334788894702ee158417382df0bbe3bb41ed854a825306b416e87ca824b100c39380670fd10486224844f032a26ea08fc1e511560d4a089c6870e22066438086b882232cd43598629156d043e5a381ad04720b4459940b784b602da083cb3b0ac62282009c4bb002503d659b8191098d03ce05285430d0e2d0459985d313ca1c8a012c0df004903a63338368807f00fc51f40b9967610dc6ef8dc91736042c15680b8802706d400780130b0229ca028c0510001038607e8d8f06f61a4a05cc0fd023d02de2568b02816737245cd810b0d321fcc6c78b371af60dec52582608163095c3728a011b922e740288d8e814b00040904051804e014459e408f967e26145a04079968e110c5214059800237245a08cf1166603fc1f0852308c9014e0008b3b046204845a085430d0e066451c8078804b0094599400796822cd450a812a80032d040008985167d00065a38b33000e0004328865b0c9e2cf459a819f069e2cea000cb410512014c20b800116822d1c2a18b330b022cf4140805880df077c5a38a5506e21ffa029c08f0002150c5528b410502001c50488f3168e2ccc029819f014a001c03780011682150c0ed40a594b228cc59a843f03ca1f445c187150b062454575862f085d023e5ba8b4080df2d1c5a184430401014e59d8b330c5a023c5a1805300dd023e59e80010a860b345a0828106d101de4388512800f2d045a38b33000e196c59e80770b020a2203bc543000e2ccc32c8b37168201dc00388cb006a2cea03bcb4906ae0da201acb330cb62cf42a682390c9e2cd45a3896b0a7201940db81b5060222d2003c007169226545a04007800e2d040478b47006a110c0af403596822cec4c280011d4e2ccc59b8007168613047498cf108da35ec12b852106f601dc6c78b9d0ae200d45a18543168200040ed40359c1628944b6834906f23b7416d88050e7a171c4658b431e9e08e40478b41168e214427a8eed01d23c4401a407796662cdc003808f16861304749854308fe) (ReplayFast.packedGroup 6 0x57a0c1cb370b9e0e1c10e82f903220b6459a81e5141a01e207fc0a11682029459b8b330b9e2a64325842d0e5a0da2062c015167a2d1c2c08b410892057a050cb410142261459f40a1802a02840318b3a8143005459e8581168d018e0b28b3d05ca08e413a8b47032609f442e80c5036a116c0d34039966a283421f4015836602945a08b3b0462005459b8039168a23cc5528b4706d21c1c47b856903e100560d98b4503062cfc5a08b1f002a243453a8b79110224ac07f401583062d1c00a845d00c60df41c083f080c706cc5a080a5082e00542248183167e018c0dd81ef0ad20574050406383662d040528b45082e2d1c00a845b038211240c18b3f163e13ac24986a503ce00f418889bb03aa2d040d98b45082e00542248b4708b6079c24981af132607044798063132e2d02031c18b00c616ea0eac82d148e243447985f111022b044f6813303e215a410b40a1814a06cc5a28b411326075404f8183167e2a9447980a111ee163444041d5968a2d040528281154a23cc4e341c184622cea00ac417168e070411f823d064e00520e0cb4703062cfc2a6817f07d60fb434d836b064e070430341b3836608c459d41b38366158c59d41b3968207c45a3417d966e167c0be87e6835708c459d4183930a2d020bec0f104e105d6704817384621604186860c82c7113c0a8414b966a24343298510825b38246bd8d0901fa05946e482008227083c21e870c8207143400881da81df23ec31c860103ad038e2bf81650a9208f40a5847d093e0cf42678453000102960528985168102965a180a510ea06ca011cdc906be008c23140b5968e110c20b8875035501ce0398b40814f040c379811281470dd45a18f4f08fe0ca42d280b481432a9459a8a15115617b41a8866114c604b204bc33d02c5020e1188b3a80ff15341a640738aae27ca036c24100fd01a65a08eed0415016e04c842101dd015e38688a502a100c67a783830b56028a00dc8a5050e0542000cf61168a000421b85811c122cf478884171b923a9c6ef835504562cfc76e8b411dda282402b8b3319e202940fc81330cb6147c0b98e93144a0de400d85811682015c5998133014a33c45a288f30462105c12b8d7d03022a943bf88f70ad207c200dc201100a1cf400d820903be3d3c4c3844700b601b40008417167e2d045048b330b022cf432d8133088e016c270851f046215f42bf8bd51b92054c0cb890900d208c42a6815305360d0423884e1121213e4018841b10ea05dc5a940699afa063c0fa81ed0b4e00f4296806901062b42036cb371af6063c43a84e10b0238240008437130e2d1459f8b4111e615341188bd5082e05f40bb856900da377c2be857f1b9213e42ed84f11a120f9a036c821012e097202dc54d12320c9c4ef88750c1500c64c08819006202840ba405784562d142c08f11082e01b459f8001168a2d044798a091dda3b746e484371bbe0d547048b3d1e22243453a8cf302e628941bc807308fe015c43a81b280af016c6bd8b1f1102277c053892b00ad01ce5a18875036501b6749807300da007459f8421168213841a087b30c2e06240e0828106d101b65a18b4508fe00046e484371bbe0d546bd81e102160ab42c08e09144a0de459b8eed16823d8420b8f4f0162006e753896d1dba201439e820903aa224c00d87b5038e01b2058c37b1bbe38246e4893f040202c407e8cf303063422039c001003a2cfc2108099168228242a682310b022cf42be857f082e0bd40228b1f094609cc1588b230f5624641b8833b13be021c071807280b73d3c0008cf302e6289429b8f61168a372475382570402297c402836300b6224c5038151114a1c3477f8f010832104c111809b12f61b82115c985168105467b08b4516863d3c23f815084531cf45018ef3100217cc47d80dd0c720bfc2e581d681b7036c59a422186be083a000cb4100020522105c58506c6155c1c642099dba3bb420442019676377c3b941d38dca05c2043cb3f10520c04043818882e324fc51f8e09006a283a0a7cb450ac605c424641478ac608c40f88b4682772cdc6bd81e117520dec6c78b9d04b6117a097cb3705ea051c41d40e3825e19fc07140bb930a2d02057c2f905ca10d2056c04505ea2cfc00e8099084220a43194015802a1a6a055c70111e629dc4c686c50ea101ae2a18701154a029453b88f309ea2684105405180a22f542c08b3d130a2cfc100854d082e29d43dc84eb0afa15fc0cb823102f602ec13982b1073e0e8c19d83710c9201ac4cb87ff03a6264c0f88b450d3e15a44798395012f1dfc4c64083832e138c0a982090a9a146c19c849314b20dbc44086750d0200540418b4114ea02ac05684af015e025c0c640ad892602b420f8505121102b6271819702760ea428280ad134618ea055c41b01560ea2034c19700a2153411f809104e6053c22184e302a619041a08069106d053e028854d047e071404881bb14b22d0c0a78b331682196c340822109d615a452c81970846027c4798aa5042e24644c4811b151d08862528b3a80d301a44df421794122de44a982170f0226320a7c0510842021e11f8087017a02442a6814f0da1075676e805a82a318d42fd81d6824b04941ff404d968e110c0a8804c80cf08ac192401d8022005c0334001803a0002051c1d50145075e0eb80a284372d1c0a8840e81eb)))) (q (q (ReplayFast.packedGroup 6 0x4c6c78a4b1b922cec6ef843703a5004e0128d09000e35f407e81651b9208040038b93166e009459a8b47168238240478581062621ea003c007004a04b40128b35168200dc5a0803f005e3a9c00981651b9200946848b9b02160d240078e93000e38241cc8b35168e2d0459d82ad040228942ee896d009e0bd40228085013210842f480510926010a027c16516763bb459a8319025634245a08f1119e202ec0408edd075a1be42088abf0e1a2294165804f168e2d04052812100d601bc000404f8a9e041c241829302ce054417b85610956048a01fc985167d00de4408985167d00be04f801382ca37240128d09000e382434c8200800f009459a8b470b02001c24a8b3a800f00bc01b8cf102ca2cfc2a68b470b0208e40128d09166a2d040528dc91af600fc04782c301960324070820d088a064c0ca8007035a0c146ee8d1f1a3a15842ae830106d6141c0938012807f00bc01b8cf10c4235ec2a18b33167e2d1c2c08239004a342459a8b41014a05946e48b3b1bbe04ec21b830d0a7204a454387090dca05c40d682d5000e0b7c26382830a0e202c68f8d1d16620474093854f0a461a1c149814311d615a404983fd01d500de59f8025166a2d1c0298b3a805f26145a0400583fa2ccc59b8cf10c422e9c05281650fe62894705872b168e0f9c7048d7b06f602dc5ce8d8f035a202c4638abd167e141c38d8313163a2d040478b8d06d61b341038449000a2d1c1b58b33166e0f9c0b28dc903fa33c431087f3144a38246bd837b016e2e746c785070d9a116c4a58e0b157a2cfc2a680a5035a202c39588ab0e362d040478b8d141a2c0c07384ad0ed61b940be8ddd009214e45744005834a06642b48005052621dc0278192804b2d1c01281651b920bf4334864f167a382c59982390b02043c0ab815a804b2d044c28025005e00dc5a38b3f007e2cec029c539020500fe0b28b470b02014c6838d7b01fa372459d8ddf086e0254372803e80a72d1c2c0811f05ca08e4022887b00a626145a04053967e0264210805b01ca03ec0464037806e2cec59e88ab1c1200bc5a38b4100a600dc59e802f004a2d045068b4702ca0bd4022805f130a2d0202fcb3f003a108402d80cf01f21d2c0434053966e35ec1f38181130a07842f6816504622d045068b471b922cfc00e81cf168a2a944798b83040203f45d4844d1a0e17a40c4894b00bd00de0128b41006e12144c28b3e806f33cc0b28e091b921884100402f804a2ccc3e7854319e22d045068b4702ca37244c288f3167e2e0c59d84371bbe019c01780a7014208043728e0b147e0f8403d80a51682261459f8165046213d46ef854311e62a945998b471b92241c0d6830b1af62c740c78539000e1b2c4a5844908b600dc029407b827605cc03d40a7968e05946e48e0904020e5c310808102f6341c38e899d0602126c24940a1872e241c310402f99e22ccc5a381651b9216040174067967605941188b41130a2cfc6788b33168e372410181cf005f38241f3802f0401009659d8b41011e2d1c0b28dc90402019c5a08231168e02840128b41058622ac0b28dc9011e080421b85ed141a2d1c55288f31706029c67980d701a6034406a80c51a0e02f405f8493016205945a08985015902c659b8d7b016206040f08ba900be2af400e8a88818b2d044798aa502ca08c45a3800f01fa1a646bd8d7d09d6027c3ea816b02820e8a053c231168e2d0405283970c4201e40cb817b09d6255408d800109a6045c212845b03ee20fc26586a3148102865a2856303e1019e59e858100ce08c43df89230c61019e678839700ce188202fc9dd15b900965a082c3115605946e4808f040208c42f68a0d168e02945998cf10a86039c3e78677072e188412b8aa511e601e4040819709d635f45c18add1a0e046c1f3816b03020404082811713b2009402f408f9c160b0c7044079872e027c3104065968e003c1b581650a9a01c200ac0f7014d003e00a8b3d001e16045a3400f802a023c0078b3514b22d1a007cb410142003c1b58b46801f003c5a08a0d002a2cf404782e30472029443a898502be2cfc5a3844908b6117410881e9056a067c0c981e3121e07940328569166626ec0ae807881431b842a1400f9682005459e808f05c608e4052800d001e0674003835b146622ec0328543168e07940ac890f13fa26ec0a5408f802a2cf404780a1018a06dc5a340c5967a00440078239119216045a340a1811e003c0528015167a0034003835b1666150c5a38581036e03145178131014103160478b41035e0da2050cb370b9e029454c8015167a08e45a086ed085a0e1c0c182fd03e5023e59b8b4101422ccc4c980f301422d1c00a8b3d01d206b4099836b036a249407f80c50b02150c59980a5166e2a6411c8b410e0e1bb4437861f01ea023c0d3845b02222cf40da8581047203342f7858a81eb005459e8581168202940cc868711d608744a7821514dd03ce32a884906d103a607f80c5002a2cf40508b470b022cdc59985cf0a86029454c8239168203a439486ed0c3e0e1c437819103e60b6459a82fd03ca1b840c1845706d6253c0ee821501e503a60628015167a02845a38581168202942a18993166e2ccc2e789ed153208e432a818b089e124c0dd86e901d20da423380f5166a1a740c883c3027a09dc5bb418b9682005459e8b470b02) (q (ReplayFast.packedGroup 6 0x1a2008c011007b00dc0028d0902ca37246c785f9001e3a4c0fd801319e21fcc1278b4702660dac2ad85431666001c5a080a51e22113c27e8433007a2e541ae84d70b0217742b98b371af63d3c2768b3d1c120dec5ce8b31163a2cec6ef812b0136114421b8107126a118c2a7802304a22614449855f1dba0b144de8eed04f2028a021cb3f1db60904039403d968e059451280b3044a382201bcb3b168208c401b8b470ac607c201bcb47000a34240b28dc91b1e17e40078e9303f6004c67883970fe6093c099855b1666001c5a08f11006e2cf4704865b144a01d42b980110346066c4c28b3f1dba2cec6ef8301086e08c406c8eed00d200ec45282cb02a2072c221857d006100ee6c781fb0fe6289412084b30e1a145c1d68a0480673bb408940119b1e004c6788d7b173a2cdc1bd800f1d26001c0b28dc903f60e5c3f98e09144a15cc5a085f9049e01d478889851dba2cec6ef809b0482145c21b8935004612cc77688a505963bcc0088032806f2d1c11c8581036a06dc01b854d0602065429c8b3a806f02ec59f4011800a34240098cf11666363c0078e93168205946e48f11100226f41d68250800b004c599800f0266156c5a38005167a38240b28dc91b1e07ec67887f3144a17e4749824f0bba2cec06c8011006a2cdc45581811af62e7401b837b01763d3c0078e93000e15cc0b28dc91e222cfc76e81bf048205a403484b3003500de01480b4806b04cc01a804d01762cfa01ac0bb1e9e04cc00788f51ec23a4c00381651b92363c0fd8cf10fe628942b985f9049e1774455854300522ccc327855b03f22d040528f11167e3b742a6824100fa233c776806911260f5c27a81511382229404d870d173a11446be872b16cd00460078e93000e05946e48d8f03f61fcc51285730bf2093c2ee80290c9e2d045a3836b0ab63c4420b857d17aa0f9c4c28b371afa2cfc76e84eb173a15342ba8241119e3bb403480311e9e224c01a81650a9a3c441e683cb029a0abc177827316a6024419f801100ad00d65918035007a0cec19a8bbb0af2063451a8273037a02440454035968e059400784eb00520dac0038e931b923c441d38a2d083617dc43a8f6102ee07ac0e681688063003c5a3857502ca1534275836b1682054c1a0829b08e6009459183a70092108c20d836703e212242548a9c804b17d4587401181522d1a002cb3b168e1604007801302660dac05d8b3f030a3d3c0088f611dba00d4599864f02ca37246c785f91d2607ec67887f3049e156c0fc8543000e2d047888495166e35ec0028eed173a177410d807d1dfe3c044e689d3154a15ac00bce0b0135004605d8b3f002604cc0088b470b020dac22784fd04220fb434a4011968e16045a08011002e116c1098985167d004e5a08025167a2d1c2c08927002603041a98109130a2d1c59f801d0a7d00960078031167e10840b280990a9a007476e80131d2605146e48d8f03f6001c5a38f11004a020c776803700862cec1568085144a062419385dd048200ec20488191e9e224c027866911562d1c5a080a51e221cac2438ab5039e2d1427a815116ce0112027cb3705ea154c3a28af2808b0f14452404380622cfc01281651b92363c0fd8b47025e153404c87f3144a1cac22e8037002619a40418eed0bda3b744558b3b00a620c4021850b080e0c445a2814f0ac6073c0df8061063a0f9c412404382ca153459d883108422d043f28003007e051c5a0403f801e3a4c0a285dd000e09042048f110e1a22941658165168e3d841148151012e3a9a01bc0310026020c7768b3f004a17b4007842102ca153400e8edd11563a4c0a28dc91b1e07ec0038b47168202947888105020220fc097872b0fe628942ee824108122cec0e18831168a3d8423f8407154a1f94001878b0e1a03740bc88a505963a9c14b833d02a100c64c28b40805308c459d40138026009459f8985168100967048b4700a62cea009cd091b1e05940098025166e35ec1bd81d916ba003c7498007126a05946e48d8f03f61fcc512857308c605142ee80231e223b7428b84b3114a0b2c59f8d7b166e33cc5a380a503563bb40148007001e3a4c28b8ef306f63c4408c8b3b02ca1d6c0078e931b9210dc1288dde80532cec019844f0372191c0148f4f07060ca4018847f1ec603ba019cf6101dd00a60078b4709c20bec21087b301c60c02012c01311022cfc4c28b4080470ae410440139a12363c0b28dc903f61fcc51280251af6292c0098b41001e3a4c0038573168e05946e4812b00460dac014812b16822d1c59d856303e100a659d809b01b224d40148037001e3a4c0038573028a17745a3816505f62d0478884210b8e3bb408988a505960544411849f006500de4c28b3e80472cdc0078e93028a17745a08023006e2cec5a388750c8d00de4c28b3e8047001c0078e931d4e1cf40b28b410ae602946e48f11168a3d8423f8ddf0136008c2e38eed03be261476e4025804a00da017c165167e00740174037806e2d044c28b47001e059459f80ad0a9a02642108b810aa6020c368403782ca2d1c5a0836f06e2261459f802f8842021a012c165022a02b44c28b40802705941bd8b370026045405689851681004e5a080130446003c1bd8b37168e13ac5a0816508420cec2a9808906de26140434013930a2cfa003c0251a12001c6be80fd02ca) (ReplayFast.packedGroup 5 0xba008c00b167e00745a380050bd2061c017801106d6141c02e8b3b084202642a68b47000a27d459e872b0bd2029418c808509260adc0c4868900aa05b407882050f4205f42cd81ff008e2a9a008c1651b92003c0058b47000a17a40178d7b03c2042c59f8421003a3b744fa8e091d260514776800716823c44753873d00222cec1568319010a289415b8189045e17742b9824102863d3c011811309f6224c45280ed02a2006477f8647008200b41f987aa8033001c5a3800f1d262d04788814302de13ec0aa80ec8023002c5a380050bd2061c00e8b3f0042007c00c8b3b063202144d5825e801705946e481fd068e150c5998eed000a001c5a3800f1d262d040528f11001606b40cb8925036206a459e8e09166e2c741cc87f3025628942ee80250ab62af40268b3f1dba15341808241038a15a40088b470a9a2ccc59e865b111604ac18081c50ad2150c5a080a5072a2cec3bf87870ffe23cc47b4011881a05fc7a7889300262a940558044801705946e481fd068e3bb40028007168e003c7498b41014a3c4459d8ddf055a10dc12780111d4e261439e8edd006e2f54221845b08ba113c0908f4f044e3d8400584951c1228942ee8573100a008c089801a80172d044c28edd000e003c7498ea70e7a05946e481fd068e093c0fc8cf1166602947888d7b0c422c743728451095a086c2ee880500da002c70481df00b2261a01bcb41130a2cfc2a68b3b046200dc5a08011167608c45a380010ac607c201bc87502fd00960078e93000e15cc5a38b411e223a9c4c2873d167e3b741208023022622941658013034e2cec3ff80008027110c0b14011967608c45a38b410022158c0f84011801e3a4c003855b02ca37240fe8347055a093c59d84371bbe33c403c86e5095a0134788800500223d3c4498573013e2cdc5a3850706d608c45998eed168202940a888a50086088449a89851dba090438683ad00262cdc1bd8d7b19e22ccc5a381651b9216041f38e091a120722009cb17083a2a1c27a845b03421142008cb470886203a002cb3b00a2003c7498007002604cc2ad81651b92363c2fc81fb0fe6093c5a380051a12013c0268eed046210dc01e8f6103f22ccc5a080a51e2200ec01b8b47002604cc1b581310b0200dc5a3801302660dac09880d916662cf432d8011168e2f542be81650a9a08c4007836b0682181427b815308e20a6c0128b2313020124211841b05420d9a01dcf4f11260544452803b1c1638242c08495130a13d458e8edd08a2086a01dc00f1d26001c0b28dc9002633c40028d0916662d044c28edd1bbe00ea028c0bb167d013e0b28a2502ea02ca026c5dd0ae6))) (q (q (ReplayFast.packedGroup 4 0x2cec43a864680172cfc5a08005166a2d1c48c836b14d22d1459d88750c8d00060028b35168e2d042a18019168200145998039002e059459f854d16762cd42a18029119e27040088001001610dc6e48d071736042c1a4800f1d2633c43e780810fe6093c0fc8edd000e2d1c788801b1156043400f80a50d0e11240028b3500522d045068b47084a168c45981f7062215ec03b802a803f363c0998035087615d4704825b038e12b409b401b802e00442248001167e2cec00581651b9200146838b9b02160d240078e9316661fcc127802903f23b740038b47168202947888b3d1c1607a44878a2503ca26ec09b858308a1006648c836b14d1005e5a3801108863d3c0008b3f1676002c0b284371b9200146838b9b02160d240078e9319e22cd459987cf0fe6093c0148edd1dda001c5a080a51e222cdc6bd837b01860a0c25685dd048208244498013114a00cc38689351dfe3c044e684f5050a005a008c00100522cfc2a6887502fd000659f8b3b001605946e480051a0e2e6c0858349001e3a4c59a8b330fe6093c0148b411dba3bb40038b471e2216042be8bd50afe00041f38b3d1c12156c59b810d144a01342ba80310482071c7a7870d112622940a8400b80522d045a3856303e100160028b47001617a400c8b41130a004200ccb370176) (ReplayFast.packedGroup 3 0x43958017000a2cd445580110052029459f8165013215345a080df002a09d401382f9072a13d2001c0030e562d040088009000a2cd44558001141a029417c82e5015e211c1ca8af900263bfc780845113a616242df821f027226bc4d6868d0139004e0078e93000e00040a2804d1dba09040058b3f084200742a68eed168e3c4438688a505960544009803f09c21ec40e8400384ea01fc19e80031e9e1c3444988a502a1006e59b80711675006653482810bda2a9447987a70ca6245409f80db026a1a1c3468707136e1d42006cb47167a160459d8063001a031c0254017967e2d1c59d88750c8d004659f8b47168a)) (q (ReplayFast.packedGroup 2 0x153400082fd0cd2193c0b08b3d1666061c2c082e50132108410c81930a520492000cb3f1682001459a8a0d014a000400e8011001a22ac00c8029001600040b28b3f0a9a2d1c007801b002e003c2ad800500522cfc00084211d26051476e8eed1a0e001c5a38b4102ca3c4459d80651af602e4120804d0006) (ReplayFast.packedGroup 0 0x168205245a08985000a2cd45a38165167e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008088000004080000000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008088000004080000000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008088000004080000000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 175, 182, 207, 211, 219, 234] 0x40008088000004080000000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
