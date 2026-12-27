import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141852))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc658523e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12f82e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2744680d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d88a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10e615428)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1101e9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcdd94242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a88d) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x102dfe3fa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb9d6c236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10c611266)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba354668c5)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11762726c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfadee25c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f44087d)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x105e04262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf05d9256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11718d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x115623444)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19626c45883) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x20238440861)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x110619268)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x103145) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x103e003fe)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x138840)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbcd722e2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x118e2a26c)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be33c4f88f)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x107607262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16626c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11a804)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1398c2)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b826)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758723e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x87)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1121ef)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1348b8)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1181e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12422)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcad8e240)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ea1d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x73066)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17a2b44e88d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x106605262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x112a23)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ae0e41a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xff5f73ec)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1368bc)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf95eb25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c440871)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a228448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb0d5a2b2)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11de34270)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbdd742e6)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14426)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11518f) (leaf 0x14685c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac6d8cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1378be)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc39837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfcdf225c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12781e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2dc4f897)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x113e2043e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x108e0a264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeedd63aa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e27c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c264)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f8ae)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19a2b44680d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x114e2226a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbf57723a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101ef)) (.fork (leaf 0x15623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x63e))) (.fork (.fork (leaf 0x10a163) (leaf 0x134838)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1111e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1035ff260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba56d236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ce12266)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xca58d240)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e23c4580f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1288a0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668c5)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x72064)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc4087f)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04406)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c436869) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf0dda256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10ae0e264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x106a0b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc8589310)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xff5f725e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac5d8ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x104169) (leaf 0x13683c)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639471863)) (.fork (leaf 0xf21d439855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1962ac45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdedb624c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee1cc33863)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x105145) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc758e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbd5732e4)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239464869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11018f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678cb)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21dc39867) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfc5f13e0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e895)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1328b4)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b8a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfedf625e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11562326a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x4e01c)) (.fork (leaf 0x110197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x114a27)) (.fork (leaf 0x15626c45883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xf61cc2d853)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10fe18268)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63b47586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11c63126e)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbc5712e0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdb5af24a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3344e88d)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021f43a83d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16625c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb355f2bc)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb956b236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1338b6)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120890)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x116e2626c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2444688b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e440879)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11161b268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10616d) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615266)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11a62d26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12789e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11462126a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368a798cf3118053dee7988c009ef33cc45ff4f779e622ff27bacf3117f53c8e7918b1e9ee73c8c58e4f719e462c6a7b7cf2316313db67918b169e233c445884f6b9e222c3a7b4cf1116193d9e7888b0a9ecb3c445844f159e2a2bca7b1cf1515e13d8678a8aee9ebf3c545764f5d9e2a2baa7adcf2515c53c4e7898a909eb33c4c5474f579e262a327aacf1315153c7e78f8a709e333c645304f539e32297a78dcf1b14a53c3e78d8a509e17290c7858f0f14693d467858a309e9f24942924f4d924a13627a5c92509ad3d2649084c49e8f247c1334f45923e09927a1c91f01e93d0649180529e7f1b6c4994f3d91c214343244f3b86b20d2279cc927007202aa79bc5a30b4a250a79aceeb0a061e1c27d4f33818624a2798cbf71dde2fe2797c76f0ee6250a796c15b12553cae41888331dc53ca630289b50c053c165348a6b1e0f143c04389309e2b2b9c7768ae89e232c145838f0d821a24d2784caf512de2bda78bcb2116463c7609c892a9e472c4c77a8b149e4f2b4c5688aa712d22aa2792ca951e4a3c847898acd1e4e2a045488aa11e4a3c4c78f8acd1e4e2b3c55a8ab7154e2aa454e8a8f1e4629fa793cabf157a29dc4b38a789e4b3c947938f1315263c845428f1d14ea3c645338f171e123c347888f151e0e3c146d08d9f13ed3c167828a049e0f3c1c5094f159e2a2872788cf1114553c367868a3a9e133c245254f179e2e2962793ca9515493c967898f211e3e2ae455d8aa715522a545508a9115063c8e5388a6912c229aa785cf0b143e3ba45104f0b9e16288a789ca871de62a22790cf1f1e3a29ca78fcf1f1e423c4c7878f0b148a291c51f8a33146a28bc5118e5914413c8678d8a549e3f3c645314f1d9e3a3c6c78b8a569e3b3c645324f1b949a3bc45274f1994b63bac52e4f179e123c4c5244f099e1a3c2451c4f0d9e223c345144f119e2a3c4450d4f159e2a3c5c6cf8d9d13e93c5e7828a029e2b3c1c5084f139e123c3c51b4f099e1a3c245134f0d9e223c3450c4f119e223c4c6ce8d9b13e53c4e7828a009e233c1c5074f0f9e123c2c5124f099e1a3c2450b4f0d9e1a3c3c6cd8d9913e13c3e78289fe9e1b3c1c5064f0b9e1228547858f0d1b2e36544f64f0d9e0a27ea785cf0714113c267848f0b1b32365c4f74f0b9e0a27f2784ca0b1e0f248c5034f05923e27e2781c0091366002a780c0091362002a77fc009135e002a77ec009135a002a77dc0091352002a77cc0091322002a77bc00512a6001a77ac00512a2001a779c005129e001a778c005129a001a777c0011296000a776c0011292000a775c001128e000a774c001128a000a773c925124224fa772c923123e24f2771c921124a24ea770c91f124624e276fc00b123a002276ec91900153b6e48b800a9db323ec0054ed791f2002a76ac8f700153b4e459800a9da322c40054ecf915e002a766c8ad00153b2e455800a9d9320840054ec78dfa001a762c6fb000d3b0e37c80069d831bdc0034ebf8dea001a75ec6f3000d3aee37880069d731bbc0034eb78dda001a75ac6eb000d3ace36380029d631b140014eaf8d86000a756c6bf00153aae2f380069d5317940034ea78bc6001a752c5e1000d3a8e2ef80069d4317740034e9f8b72000a74ec5b700053a6e2da80029d3316cc0014e978b62000a74ac539000d3a4e29b80069d2314d40034e8f8a66001a746c531000d3a2e29780069d1314b40034e878a56001a742c529000d3a0e27c80029d0313dc0014e7f89ea000a73ec4f3000539ee27780069cf313b40034e7789d6001a73ac4e9000d39ce27380069ce313940034e6f89c6001a736c4e1000d39ae26f80069cd312ac0014e678952000a732c4a70005398e25280029cc3128c0014e5f8942000a72ec49f0005396e24e80029cb3126c0014e57800e12640024e55800e125c0024e53800e12540024e51800e124c0024e4f800e12440024e4d800e123c0024e4b800612340004e498006122c0004e47800612240004e458006121c0004e43800612140004e418006120c0004e3f88fe002271ec47d001138ee23d80089c7311dc0044e3788ea002271ac453001138ce22880089c63113c0044e2f889a0022716c40b001138ae1c680089c530e2c0044e27850e0012712c2850009388e14180049c430a040024e1f84fe001270ec27d0009386e13d80049c3309e40024e1784ee001270ac2750009384e12b80009c2309540004e0f84a60002706c2510001382e12780009c1309340004e0784920022702c2470011380e12280089c03090c0044dff823a00126fec11b000937ee08c80049bf3045c0024df7822a00126fac113000937ce08880049be3043c0024def81d600026f6c0e9000137ae07380009bd302940024de7814600126f2c0a10009378e04f80049bc302740024ddf813600126eec0990009376e04b80049bb302540024dd7812600126eac06d0001374e03580009ba3019c0024dcf80ca00126e6c0630009372e03080049b93017c0024dc780ba00126e2c05b0009370e02c80049b83015c0024dbf804e00026dec025000136ee0028023000d36e60028021000d36de002801f000d36d6002801d000d36ce002801b000d36c60028019000d36be0008017000536b60008015000536ae0008013000536a600080110005369e000800f00053696000800d0005) (ReplayFast.packedGroup 6 0x6847704f598a42161280fd01f126d41de7e490769e270cc43e989309e2b0b6c4974f118bea17dc7714f23876a24d2709cee9095937be6f78e131dc13c2663582fb18d943f687e8f091e463c447b18b031e2a3c4c54a8f59153a3d6c7938ab09e273d6c7938f13156a2b2c7928ae49e133c5c59650fd967e2cf487e8f09165d43f67b18aff1ed63dcc78dcf1716553d8e7b18f1b1e322b2c87e8f13156d3c6e5708f19158e2af455f8adf15a625ac5684f19a1fa2acc54a91019eae2a6287ecf571eb22a7a7abcf5721fa440478c8f1b21fe3c2a880cf0514dd43f68758a7ca1ff43fc87e8929147a135451f50ff925e24ac51f8051147943f651e9093147d43ee5f48ef917d543e66118ef7184943de61890f718620a6461950f7925a43dc61882a5186543de4978709186543d687a892919ce0df467450f599ce207467450f3926634dc44d8d389e3f24cc6b190b11ac143c66c18f011b093c866c58f031b193c4e7ac8aa31e2643ac7908a809eb33d648788f051e3d43c68758a7e9e0b29a47828927010629aa877d0ef182e30541398934a1df24bc60a86e9182d43b649b8ff31fa62322875ca77206a29e2874cad115a616ac2d48ee6a1cf01ec0374df39256056c6f9815ea1cb3b9c7798ee4a1c724b43fb892d097e1c2c39650e1926e237431288d0a1bf23f44468876a1bb21f44ed8876a1b7141c32450d9904a435e444887aa16742cc86550d58a7e12cc25650d39e1a40d433081d4a1a314f429f8ee2a19f1c14443887aa19b0c043af892ca1971c5c38d8348a19334741df8d1ea18f39ec77350c59266211c4ea8848a1871eac49850c186060bf477250bf8206420a85ec9371192278446850bba16224ca85cc423126d42de4978f7f1dca010c7e850b5904e20a477150b38e0a0d8449650b191be10d449b50af9252162474390ad8b2a3b9a855c379069542a60c181851dc1429e235834aa14b0f741ef8940a14715d449350a192c6072a84fc1e501e6073284ec69f015d426e7c88ee5006602d284cc43703d2072284bc18500dd425638a87191dc5424e027892aa1230e7c1ce8ee0a11f24bc16d82df12b6423640e8928a1171db43bb8ee6a11324c43d889d50f653a1e49485891d0e1612843c7ad126142164218932a0871f2482187bea10707940ee508183aa076c6fa907f83ce3b9283ec081015541ee43a882b126541e6443870d10ed41de0e3895f039541d62d685af128541ce280856ea0e318543088942a0df184c30c8942a0db24ac497902907f6400c16a815b1c2e37cc7724fd38f3a3f4a835cfb7126941a62a187eea0cf1f6c3eb8ee6a0cb1c344188876a0c725c40b050618e1a1cb282fcfa30e5d417616c892ea0b72d6c5b8503d974607ac5d24dbf9b7a37246df903ca0b326e42c7503da07a24d282bc7c9137e1f0a82ac0c71251414e2e18932a0a31ed4498504f8f9227043e3504d8b2e182c3604e9792563fa44b98fa89d373a6c74b504b8bd641262e185baa07f1da481f4e859d0a3a2c2c550479a963bf46a65045930e082a821ce891fb541061178feca07f1664411503d9256042c1178fe8a07703244944fe78d3e3f9a81cc92912ca030a81bc34b13460d1a81ac0910a4624a2819cc8f194540c66788efb19e540966b69024a05f24a411b80c2a05b0e4420e502b934a1092814c92f07f60b62813c78f0f320d1a77fceff1aed409677f8d74a047150c2b850218e1e1cb280fc427130a107280ec7811261406e4968ec11d8a1caa80cc20d1306082280bc9270d3e15042b84eb5925a3ad475b872aa02b1a7c2f89010a0271b6449950118c023a942ff4ebf9d1e3afa807c5f1121a21f275fcebf1dcd403629e84faa0173aac75385fca01320243fb8348a00f10cc0c384229d7f24b475f8ec30e55401621984229d7f3a3c75f500392560fec7d4500190f627ac43c4fff925a1cb44ec872a9dff35c477f8d729ffb269c1a74ffb8f2e3caa7facff512513fe631f863d1dc53fae3cb8fea9fef241448d4ff58b0a270c2c34ff38c7618e47714fe39fc6249a7f8c9270d3e15042b74fef8be221f27f6c19904113a5e74b85fe9fd71e547714fe982ca24aa7f3c6a91fcb06341054fe38ade270c2b64fe18d523eaa749ce931dcd3f7e47488ed12853afe75f8ee69fbb1f1c4f187c09fb73b1c7734fd9925e1d544ec87529faf1b5c46d88429fab271c7ea4f899f1224c27eac92d0b863b8c38086cd0e593f4e3cd8ee29fa324bc7e7899505b13f3e16e892e9f9b18dc49b4fcb86f224ba7e4c5cf12653f1e11b82129f8b1a7c2f88fbc9f873bfc19a84549f831b2c3964fbf924e1fdc2a6856e9f7b12fc44785fe9f770a441458ee09f73021428889309f6f24ac08583f71e593ae63df8eb90f893ed608583b09f6724dc31788e111953ec6493821b00ee02ba7d7c21b031a083a7d6ceed0b8217b42dd4fab8302084a7d4c15f12553e9e49b88d113ca23327d2c9270102086c0574fa38eba1d647734fa18ae6249a7cfc3911f3b110c20e4f978f9a3e5a7cdc36106923e6618883131dc13e267c487b11f2f1f447734f958aee249a7c9c443011e07527c8c0cb019a3b927c7c98d0c913e363bd877f1dc53e2e1b089269f1324c43d68ebf0f613e1e7c08f8586120c147704f83924e0dac03c80aa9f030a5479d4f7f85c60ba47724f7d9b26)) (q (ReplayFast.packedGroup 6 0x2eca91dcba1176948e65bc8b8aa1fb43f45b45237a1fa2d9a7abcac31ed93d8e7b18f5715353d8e54b8aae9efb35ec7be4f619af23df27b5cd7b1afd3dce6bc8d7ea46b48d45a84f1ba46a2d3a87ed23521fa2d4a7b7cf6f166d48d691a8f1b1ee63dac7b08f63160148d67b78b3aa4673dbc59c4f7d9afa3df277fcd6f1dfd3c7e6af8f1ea463357478f513b9ab644ea917cd592275411e69a9046a45b34cc8234f519a623d4287acd2f1ea13c3e6968f0e9ea733947a94f0599c63c12818cce1206243d46755031a06233d2915cca924533254913cc85244b31bc893cc5921df43dc6214f5f98263d7a7b3cc111ecd3da66078f68a1f3302c7b850f79eea43dc87c8c0921de306287cd0f9184d43de87b8c349e632f647984f7b97ae3dea7bccbd51ef143ee5e88f769eeb488c7ba90fb179e449c5ef50fba1f62fb2911cbb924432e9c90fcb91243b2df490dcb6f21ff2d647aecb451ecb3c5c5984f6d95ae43aa78bd0f31e2e3db47b28af915aa3d7278bcf17164943ce56090f1952e2aaa7aaca2f1ea93c865168f549efb3df479090f11b113c867908d909efb3df487990f11b0d43ce7908d8ea08f411c6a490f31a7d411e8238d529ea33d446a390f31a793d468238d509e1f3c3c6a290f31a753c3e8238d4e9ea73d4c87a8cee9ea740c467c4f059e0a43d46764f05a06233da7afcf5f1e0a43bc6104f05a1f230ba7afd0f718793d9e7b38f5f21de307a7afd0f918593d9e87b8c3a9ed33da47b390ef18393d9e87c8c2a9ed343dc61c4f719ee23da48778c1a9ed343e46144f71a1ee30da798cf311ee2449c5f34f71a1f62fd27bdcf7b1ee2449c5f24f71a1f62fca7bccf791ee2449c5f14f71a1f62fc27bbcf771ee2449c5f04f71a1f62fba7b7cf6f1ee23d8457e8f689edf3c5c59450eba1d63dbc7b38f5f15f543ae78b8b269eab3d548758f051ea63c3c7a890fea433130478c8926a42f337c1b18cdca42b20744948381103224ba86acf0b212a3b8c26890d49f971c3c38987051f960d1a84bceeb011e425a909ceed0266041407652119dd6141427d4f019e0223f448a508d9dd601dc037520fa41e0df4846520f8fba0d32906ceeb011e01ba84fc8890b9e1812850c1e501e6428484f520b9dd24352824ceed2091420e07f9082a413203c40c834e9fef3bb4098810701d93c0e7818ff6a0e7249c2a29072a40f3bac8065205926a23c47da4fe18d3e3f82901c2350d71480610d8faa9f3f3e7c49b4f358aae18a479a51ff87f23c0c1bb845f090147f6493857113763e528fdc20b12f6083a8fcc35f1e020f7c22c8478a3ef24dc21289a70841415649b84271316108281cd03920a93a167428928a3eb3bcc05351f3884a24da8f8c41d126d47be2138936a3db0ec449a51eb863e24c28f4ceef0d91479e77e88b4a3cb211449951e39dee1bfa8f0cf0108f1477e0578926a3bb15bc49351db8ada249a8ecc571124d475e779853aa3ab1ecc49851d38f5e24c27a7d0351e9d47467778258a39f1ec449851cd9de213c28e5c73512594726399892ca38f1d5c49751c59dda03b28e1c31d126147061908930a37f0c8c49851bd864e24c28ddcefb071d46e61928930a36f3bd42f451b59dd601ba8d9c0a9124d46c60558926a35f02b449351ad8162249a8d5c2c3125946a67748028a34f058449551a5858224b28d1cef7051146861d98934a33f0eec49a519d877224d28cdc3b71269466677e840ca32f057449551959de201a28c9cf0d124a17528c8ceed0b75463e77c824aa31b0b5c497518b859624b28c4c2c91259461e162892ca30b211c4995183909224ca8c0c72b125945fe4258932a2fb1cb4496517b9e0224528bcc731125945de16f892ea2eb0b544975173919a24da8b8c8d1126d45be781891aa2db232449b516b908224ca8b4c8d3126d459e4678936a2cb232c49b5163818224a28b0c41f126d457e2c58928a2bb3bac27d515b8b1e24a28acc5851251455e2c68928a2ab161c49451538b1224a28a8cf03090144061de83c11281453e49988972162421278cc039098624b27b0cf611e322b6c56e8ad315a23c9c8a78f1915b63c9c5688ad315ba166c55f8ac3155a2a54880514f924e034455e8ac3155a2a548804f199e32453c8a88f19152a44045578a971eaa43ac7828f531e1e43fc7a88a2d12ae28ba8a8cf1915522ab454a9100a29f2a9c5568a95220145360c082310429452e65d9067197945261b387f30695451e30b8f96a28b24ac0999143820a3cb28a0c927097e405a7ebcfd7126544fe0628928a27b373c77250ffa1fe290278fcf1f1acd44ee78f8d649e333c645644f059e0a29b2875d0eb14f544e6397892ca26f062c87351358dae1ed2899cc6b05d631b2873ceeb0612439a898cba30cd62e92897ccbb0fa632f2896c811125144ae7c2835d069d44a677b8ee4a24f2f7411a8bdaa24b2ebc5d88ba3174a2e5c4c78b8ea24731ac3af8c6ca2430b1c496511f8156249a88ec10b0771446e49682cb12aa0b1a7c5cf8b1e7144667cc8428a127424c26a8928a22f222486e511588ce0852889c163125544461a68999068d443e497828d06f242da886c7cf0f96250a885c77d0f023e767ce8936a213249c0598955015d441e0f181dca20b0fec09283daa2071c4425b872c9e1717b42f98ee29e4b087c1054f5b8346) (ReplayFast.packedGroup 6 0x4eee56980d115a14ee6485882511a94ede7718f0b0b824c929dac02b23514c16982892c9cb7396c72c9158a61b457c73691589d773aec98653b3926e23bc9a153b18b2e16644a153af8a1a421a9d6c9bb20a14eae4948ee7099e42ba9d4c9290b2614548af53a787ee0f6a903c51b240d4e96439886f22d94e8e09b93a1846e40629cfc89912654e7625f888f1e1640429cdc88b1e013af689c8ebd22f94e66495804b1256100408581351e59474613891d09d6f3b0c75b87c2a72f4e5c404836d12594e5e4028930a72b00bc8d45393925214847fa53918b3e16744a1538f846e24a2993c92d1f464c9c773538d85e23b929c5c44308514cde0459336a66308bc9984f0391da3c0a9c4d03503a94e1e47785210f7d4e1614b829326ad4e0e5aa817d16ad4e065d1866f174943ae5a192269e4f326c6578cc29ec73d8c79390eaa6ff3c6425f91b0a31f05dc06e918ea6fb31d49bdcc4918bd4de65aa860f16ad4dde2e38f3d8d4a3cf29bacd1d10ba347a6e3d1df1b8e46c29b9cb5502e22d5a9b8d34d08864d0a791c9351e4626548ce536f8fa2145c3e2536d9a0e344a9b5cf731ec14da65bd8b82a68b3c2c9a24e8d974619cc5d24e959d2a3a348e7536781ba3b92781c89f1e054d964478876a6c741447479086a6c324cc412935f8dae221c980535d8d9647a29adc40312554d66151829d1dc14d5e0ca81971dc14d560c4818b1dc14d4e6498c9aa6a301048cb534f980a404c603534d889224d29a5ccdd252e337a744c7c91d121efa9a4c10b12694d1e36b884ca68b16f48c85343a2ce27ac8b9533b8cc64cea7dccfb90a1a46c29a0cad315a2036c0708ee4a67f4644771533da67a24a2867d0b5219d4cf611b9162a67719a44a153399966331a99bc07123694cd61bc8928a667301479f8c06a66304dc104532f80964ac2996c36106920a5c1498f5aa65708c47f6532986ba0d22993c6d322f14c962ff8e730c094c8e7858876a643342498fcd151a454c767898ee4a63735042018d429cf3498c87a8eff245e3dcc8128f609ce339c473c9154a633199c77353178472250298ac34d133a0d22989cb83172d4c4689c89d122f14c3e281915ca61b3b1c3e34e93925214843e28eb91d26457a985c0bb1e594c267778ee2a60f3e5c77386e50f914c16369876b22f14c0e27f915ca6034214753917ea5ff08244bc820e9cf712f489c8e7b0c014bf68ad89bf22a539d68be8e7523954bee49485930a2e457a97cc937031a4bde2199160a5eb24c436b88e7210d4bce49684bf112e45f2978c51d22b94bbe49387ff097e249c28686a523b94bb673c8e7523b13cfe79f826112614bae44e888310fd4ba649683e3006e46aa973c1d912e2076a972c85d22d54b8e44f916ea5c3066495052df81ca038c4a052dd91b624dc85d818721714b6e25a8e12a5b308bc10a52d78bde17ac77152d58bf217ec84252d3896e384a83ec02b20f94b2677090a925914b4641a8937073624d2967c235206a4562966c0f12597041c8e252c981e2047c8e252c78bd64122962c9270a12164c7d052c38aaa249c3fa85090b261a7c7d04ec1a3063b0484252c18d9a47a295fc69b257b17c434c52bb8436060410a52b99dc242a490950b1882242c2783cf07124d418e49590631f514ade21990b1a162459295ac5f111122202959c295253541f6493822120f94ac6015812323514abe495816f07e246641d491a6a55b24c4219807b23d5401e8038936a557067c0ce8ee0a553249c110807723614a9e1cc83971dc14a960b4816d1dc94a8e2f8888f21b94a86117821f02420852858d0b112654a7e2f89116a53b24dc46d882522c94a6e016813b23514a662a7915ca52f0dbc4008930a52b0a9c1548ee0a52720b44178ee2a52320b4947c6e723d148969128cb0a51b325c658528b992e32aa944cc71190d4a1e87b8c5aa50b311462d50f9988a318287dd0fb21f14a0e5d48bbaa5032ea45e0521ba1fe2e4a911cb7f17253dd65bf8b989ebb3d745b84f179e2e2d327b8cb3316993dde78b8b46a44f2ccc5a3522ba45248ac6605229a44a48a46565225a44a489c64c5225a24e48946445127a1de449c63950efa1ee43bc62e50f7a1ee3ddc7b88f75181943de87b8c469eef48847bb922317a5488690f92211779487e90e921f1755487687f921d172943fe87f921b170143fe7ae90ff16e53d767b28f5d16b93d9678b8f6516913c5e7b68f17166941366d38da51dd201247dd8028a07f1ff477d903e9df31a8c77c904ca4ff48541c150e586061d943b382fd21c940363cb84ff1dd618c428e900ca0973bb4417863d209549f635e861ca4f71af42645279903e137293bc8a70bb549d647a8862a4e723d42ec52719226228a937c91310c149b648985d6a4d7244c29352699226136a933c389070d49961c480549e3f102413650f1889609aa879c47307953d5e23880f69ec73d8c7ab50eb9ec62b0c87590f315b13db67b18f6d21e22b12823d0471e3d48b69168f1ea463411c9185263a45a48c2930cd1b1a51497e68c8d28a4bb346c693525b9a32349a92ccd031a1d495e6818d0ca4ab33647a9525399723332928ccb71999493e65c8ccaa49b32dc665524b991e3292924cc6718f9491e6348c7ca48b31a463f52439ebe3142798cbc71e6149065e48f30a47f2e845d9523d973e))) (q (q (ReplayFast.packedGroup 6 0x52d6a5a8932aa0312bc70954ff86f20d42a7ec92b009a101c7d4817f02f22502a7dc6d725e5485e90b9256a9f3310462454f7a98e53344a054d3a9a644bc4985093a12624aa81dc7f5126144fe494913f12b640eaa7acdd71bb60722a79c92700fa4422a78c71f0e3a53627a3cf3f1e8d53be66194eda88a334481854eb9b7236c483f808d25cd53a64298d1ea9cf05fc4a054e596aa41bc5ab54e396aa05fc5ab54e1856240a2a6fc929009a40ba6f1cde31bd207226efcddf1bca0722a6ecdb91b6208c484054db924e3e844da90a2a28f2d545ab9379228d536631a86331dc5535e3d387a9210953567558ee6a9a732ec19b8cbca9a336e46db8ad315a24d040698927281624a29e6cf3f230949866828d071a2e49849318eff279a409491793ffa7fe43d2a67c8e522f5533663590cd18d9532e62b874f18a9532685a86cf23d1531e6368c6b05ea0bfca62c92f224624b2a61cc6b134231b2866d0cd05f224baa4ac92b026e5252a60c813297f1fd43f754bda86e4e82a5dc359126152e606885a9124d528e2a384ff0c46528aa5bc12702563b82a5ac5cd11124212a59c2a5053224bc384892ca96312fc35485fe9c47388c7724de1838a37840e554af972e2eb29fdc4bf27f5514e4938aa928a54c8687a944326414ebe9d78930a0ff079483f54ad860e10cc21454aba3da386c8ce507d924e0d7483e8926a95324cc2e49084a94f24dc221818723ed52963c687911dc5528e3c8851f22b95286186949f84ba0a2c8e8549d84ba0b32746c4b31c254e069c08e8d1dcd526e1e18940a8532e8ca148ba4a8ab515449a5499925a44844c99186a92f510c684549587f63cb2a49c993237d52469e1893502123c8aa47c5091dcd523649a83f723d9522e49a83f7233952261e28934a90f15642ab8ee2a90b40d43df52cb82664b2aa41cfc922d5520631b947f91de2352809c5010d9e3b8a79fcf3f202624b2a3ec04d205151dea3b89329ba324bc495804507f641746e89002a8f7010c81c4f0781063c1aa3cd3c31de23b92a35d46b125551de8f289c722fd51d646e88d4a8e707744b281d8a8e30134494546f81e208840e2546d911e2202a35c04128d308ec79651c581de03ec8e2546780fe46faa32cf331bb2458aa31cc55125e31d463b912318824a128d5c92d006e0f9c8d54ec386ba0c2c98a4e75a39639d47618ee6a8c31544978545f926e4d343c79166a15b164c856545d9252454c4de91569bf307146fc81c8a8b724b412f918aa8b303bc07e91c4a8af173444485fea1270144849892ea8ab1ba4139892ea8a73d8c7b693bb157951467c29328a5a7154c2f784d125a5513e49691a513364622a26c43323d5512e77a8ee6a5834a4c96054498ffa201c4a154479e7e24b273cd01327b647a29d6c931275a474a98dd31b1a2e49849ff8e78a4ab4c6c73c522da63648b290bd21724a93c3e98d8f0ea063485c81852339e4248ca87dd33321f543de79093331eaa43dc6304f69a6663da290fcf211eaa487c5e04f67a6663d9a921d33324853c6e7908f1a9edf3c847b74f179eaa3c8478b52359e4248d2877cf2126663d5487752879eaa3c849999286a4373c847aa921aa43b3c847aa921ca4533d549998f212451449e7aa8f212666449c6434f779eaa3c847bb52219e423d5491052599eaa3c8490f8bba9ebb3c847aa8f5c9ecb3c847aa8f649edb3c847aa8f6c9ec73c847aa8f62a1ff3c847aa90ff173148e691b9238a44b3c849998f552449498e98d9262a08f4c6c8235231a63648c27a8d31b1ea143d698d90f4a69f4d3c92c5257a69e495a782d2171e093d4e90b8cdb1ea551169a78cfea8874d3c68054418a8a1524771543f900e45eaa1ec44707e60dec11f845f22a150ee08491c4a87308c49005437826204d47705435924e0d846e35433926a50c608581dca85f04f409f8ee0a85b40f45d7542b910622144a154298cee19d4773542787b234aaa12d3f1237625028e7d1d313a2473aa11c7890f163b8aa10c3f7020e3cb2a0fce1f1dc9507630389c70c01506e8cb897d1fd1439663590e518d94ebe3fa93aea83324b417480332311505e237890d23f5505614982971dc1504e49b863711de45b2a08c5190f85503e10d91faa81b049c792540b95a6166c568540988d63e02a03cfc90b9a0732a02c0d901ae4292a01cee70dc6410a9e5d29327963b8aa00c137045e08429ffcd251a22344a9fec4b327f71a942ff53f99a3a4f0c68f53f78462083a9facf551e422d0c7ae53f3904a242c8b453f185ca0b9c4a053ef901e1fba9f6cf7f235b09bc8bb51af924e46bc4af91aca7d7132c2588e12a7d301f40f381cca7cf24ac117810b22254f96315819b045e084a9f1d13318be4f8661f8c48a7bf184c5aa53dd98ea31dc8998c3f25094f6e38087071dc54f664479322a7af086c23391faa7ab1c1443d53d3878e24d287ec88710fd4f2e49988db27a31b3c84252379e4248dc9e88b4126964f2c87e53d19e3643f29a5d373165d4d3e67d92d119f93c8657a8fc915ed4c6e49a931b12553d567aa92191e414cce999934f1259485e66f8cdd279e485c9a5892ca79f4e5c49353cd9b023df29e5cf6f24694f261fa83daa78f3e8c8458fd0a78b00fc6df91a8a787217442d8ee6a78304dc09c8876a77f24a42a8851b22b54ef620183f710fd) (ReplayFast.packedGroup 6 0x58e61a7899f06993b1e7639056ac6f11ac9985635826a3e62b19c379069558c61bc834eac5f0c541a3562d925e0fec1479174a9771e643c7877d29760d3ab15ca9512522af4a058f64ac5341fc0ef5627952a3db4a2955cf970a2e5cae75625a88a318ab11c9310ffe14348615321aa564c82b10c691176d587e38687111dc55876499888722fd586e31386291dc558667bf81f527e13db67b68f6328162afab0bc9310fe64142b0ac13725b1584e783808123a558467cb87b90f7a4c32b07c87d13ba21ea809c931275a404c844560d805e4864a0e560b846a1a1480c56099ff257bab03c4672acd3fde9538ff6ac0b17d48c85603826604ec7cc560186e60d5c1a555ff926e0e44a53556986aa55a2860cc6b218231b2915cf79175a2efaa25cc6b289631b27aacdfd1dc94ccea768d069f5708647d555fbabf645b2790c181042557f6498850d2bf940c6ad490311e424ccc7aa922b19a53de6ad48f78a1f756a487d4f7bab523dea920d5a924813cc6ad48f30a1df56a48775287ab524a1a893d5a9224d57f649888e1210d57ee4e69168abf3235c9d854c18a865302afbd0bb22d157d61b58930abe71fb41a455f18e0a24b41838359219557be1178208abdb011c8d4547f8f1e51faaf5c21925b157a649387ff097e4772af3c93711c21df48b955e59252013499e55e3926e243c3c7916cabc3150434e8698abbf20a4a875369975e44948989368abbb20a494f55dba17623740e255d9a9124f4c77255d7a73e4312aeacb550c2e2d5aae9c6e50f9a413aae8cc6b0ece31b2ae7d03d175957366828d06a8f34f4ca3c54d5a64a5354302538d886247829cfc3e5273e24b2784cc6b18da3c249c655cba6de4c1aa47d48f1261572677b8ee6a8f35224a3c55c78a3a4562a47d48f1f1155be49887cd2add537604694dca91b24d4085948cab8b07a40f18940ab8704e4820513f811a44faae0c1e5020651caadfc92f22ee256c78a55bd8c5e18c477155bb98d6422c63655b9925e10040269174ab6f249c10d8927019653caadacf7f1e2956c6ad88934ab67100449755b188023ed2ad7c9370f3245b2ad6c889126556ae495822f026e3eda851c927214626d496255a9979a41b45e55235a46a2d0c5a5535ba6b624d2ad3c54925b54cfe949933eab4b0c1c99455a3925a00ec72f912107d60f8c43b55a1a176236c8df559f8b42169c7734e839d063a74771543b83060e54a1d559d810208840e289810385566e95b88251265566637384d11dc5565e290930cab2b385470c91b8ab27389c71091b8a05b18ac316893708860c1c231902cab231a6ca2b4fb5926a110c7da51e5926647944e99182ab1f153c2a98ee2ab1b24bc026837922e9562e0b7816b128156264128ff911a9561e280915ca3eb1efc4ef87c0a9eb1fa4a5983489bbf377c6f194f523e9561643f89c910e9560e2358137042956066e18dcd232d4116822820caaff0d8c496557d86f24d6481b52d983024b62abdc6b10a82457a95ec90d0d62150495e55798a821a62abbc21b041555b625c956caaeb17243025573902248541a54de1839637846fe8f7eaabf384c96d955eaae302040e2556f8daa4eb2ab6ce6f2839482e722920aaad7134c268905caad30d7c4a055678436082a851d0a3124d54567459514a14714242c990a2aacb24a440b9392aac7072c4b181cca4173c2c9055561926246e44b191bcaabf00ec496555d8e3a1c7c7f9523b91b65542991c889264548fe91f923b17462e945cd898f171d556e49988dd2109556638f88769d17476474591dcaaaf086caaac18d0429554e85d88db294d554649b9165139e45a29a7c54f0aa63caa7b4cabd152a3d8aa21cc6b18da44cc3ba892c9ea73d4ca2152579ea6495a7bccf791ed13c6e78d8b62a46b48d45b25443a8864d3a8f4d4431a153d7e8188cbf19a53d9e7b393331ebe314aa23cf67189d51167b38c4ca06340c4a224f0599ae3c12836c2270d52249a6e8cdd120d9532672494c89cf3392c41890951cf2511c8f452c19c924b02aa7c21b26aa083a9e5d3cb12655536235821b026e4b62a83c77d2a0d517e221945ea86723bc9a69432a7e74fcc49b542182665082996c98b2659552e2a086ad0b2e454a970c46725c14a463ca9290a93718a42819298a59b047c966529b85364a6a881d1031259447649a844322393e96493835d1f4954b614f952ca9430e5ca5054618f225182a25c76521821d9ca2550c99a3a347c864949aa5970e5496551cfa39e24c2a0dd41b12553c0e40a8f02a6234c444965549926a385c71283b2aa8f11a485d88bb217155160c78f1d0d1608227a2cf3f1e89550e79f891f04c5550679f89210db94f7e9ef8b569ee348cc7b85343a68624daa9fc6310c5e54f638f871d1dc554ee36b888722f954e649988db1d8154de4779166aa6b0e4ca99c3951dc1472625d91c8aa63236c49b552f8dae24b2a96c39323a154ae66a8f04aa5311248b44fb3926e20cc7d95527826a549602591a8aa470fa48f05521843a085c4a0551f926e277438f8f2b22d95466a8c8936aa3b24b444784bf22f9546e41288db22d154663be88e10c4a4ecaa8bc77d11de1f12a8acebd1dcd544e3be8936aa2312cca2b550f8b8a4642a86c93708ce42e2a85d343126d54260cc938aaa0f2384a81550584360722a81c62528fd)) (q (ReplayFast.packedGroup 6 0x51947bf573f9266221c36b90849e430864790573d8a8e152c771573b84320634108573986ba3e1498a56d190225b42b9bc51723ad42be0c0963aad0724a48569683215d5cd63e891d4add7416c7ba5047851a42aa941d21b207a4a0aaf3d5bd2bcd41a6485870f102241a2787d0f51e1e411ab40c7f50a865a0296fd2df22bd49ee93d86e0acf731dcb3d4e31ae522eb271bce371c622502b27c359069d3c9e6638c5f2a5631d47a98f272c9d4df69be96eaae672b4c06a8ad0ae631c3c48590fd904a43f2b80cad315a25c049a0572f846e0852b96d5871dc55cae77a8f089f434ec47d05729a2622e3ab8ed71d21f55c9e77b959eae4b3f2484254b7a96e082ab91c23b22c53c9eb3d8f2729d95c8648887172e0d5c7e8f48d149e9b424c7a6571dade24a0ab8dcc41125a24bc62b91332d894c6e6358c6d2ba24c6ab8cc4cf28b9518e146892ea98759eca619462ae2f317cb825715a07a2eb2ad9c90d26b6209487e87052b653eae1178faaae2708b4883571197863deab87d2a7203d5c3668e95d91a3d4e3622b835f271956cead9892aa59f5704967570b9e2242d443e570996be59dab83c87913ce21d2a2dc2e328b548ee49b882524755c1663a967aae0724dc470863122c95c0677a959eadff06440c98ee0adfb18d490356fb90f6272c43f56f99302075a929d253198e485ca95931eadef071c4b681c8adeb416c5c256f38a12475ab78d05b2445510e6358c6d28861dc44a15025845e084a8adc51522b544ee787913b20495bbe6258c5eaddb31d4b75d67b19354f769ee967aadd31b5cb0e538187d22502b25d64b1dee4e02b73ccaf29dd5b965df8f78adc701cc8da56e1954e249c4948abd2816486a92ad25512593d068498f40adbf24b4146956927e246229c6c22327195b769be967aa4ab462c4ac9188a443488487d531fa4b6525c98f9254ad2708640c69692adb73474b338d1ea56b243441292b4a537011c94d56d9ab1e3b8c2688e12a6cf035c9b3546d8be251b2b6bc1cf1fd15b5693484c6ada708941b8938ca29b086c8a656d18fe61c3c3f756cf9dc6526e28e949aad9b24cc36b888711ce4212b65d133187d5b2621e96c7885a47cab62d28525115b0e31086231dc55b063e891cea0733e4481c56bf974607c45d256bd9252205c290915ead77023477256b984620822b5bc5c32a795ad625c859523f95aceb578ee2a8db1c14a3656b18a023c2a95ec63725795abe77490d4ad5b12fc4479010ab97205cae556aba42a20441a356a98456085c10856a7a15a47f2b52c6d7218550463e89410ad2b18d4b4a56a38b864352b50d0bb23e55a7e1ba835506954df662b892f125a3104899937cad3b3bb484a969b8a9251047c6968cad334e5c3fa8348ad2f425494756958a3e561ab49c23722295a467cb8509211159c62a0854d2ce153663198635212a536485a968cad1f4e5c3fa834aa51f1b3c413928ead1b1b3c94752f58a1a4bd2b45c7ff0dae45f29b5d2c51dcd50060c09400a08f411c89d936aa7bb315c4978c4b18be4f728b7c81b22dd59ae3bc966aa7574ea49d552078a02481ab44d56f291d5a1e3679086a87703c4a1d5685a69a110c8b4515b9caa394c856915b13724ea2b25cba32c962e92b41c9bf22b55a06a9e967f90221fbaa80c4cd1e22540477152f7926e0c1c97b567d9de63b9a87bc86d10e24592a60c717298159ce6df9672a50f4a1c94450319cda476a96dc4d125b559263119206a75f1b3c9d7531b8eca3b9aae6c6670cca4cec3b18ee6a6d73bfc812936aa45f48bc812564fac9e47a4ae6931aac9b5934b248a9520614986b279260a7eb592454a93f4a4ab593c92a5289ac9a4a22ad4d649152a56a487b521f952a592490f524bac9a492a819d64d20653c5e54a8f16a50f2a54b249286a4372a54b24921aa43b2a54b24921ca4535934b248a952b5248a27bbca951eed488654a96492441496654a964924b13d7654a96491eb93d9654a8f649ec72a547b1505bac92416a87fd649152a43fa91cd649247148deb24923716f22e32912d64d2c922a54ad492249dff593c77f5025ac9e4092b3dd64d191559e6b248b76acef59245ba5675ac9a323297ac7ff25e959ae38b966aa0b341648af5673807a46a28f7c93723de26248b04fbf9f7e0d1ab38c92906f20d1ab37c379068d4c663329318acdb00bcaf6566b8fea24442a693eeacd324442a68698a24f24a42a0881725f64eaa974c92d06c24ba2877d6492c9a2a5487792892ca2449ab33d5d91de64f0a967c10303ca42fc96781d89d3f3a6474f9084abb7598caed5665911217c443b566391b602044985661abb24682940d2811ef1597e7e492caacbb4a9c214565b9112583ab2cc887104a21dab2bce272cab37fc77256538d62187c95f4e239bce373c71156178dae585ab28cc552986315ab27c9351ad211246b5564d99025934640878119055936498830b190544965ce9124a8fb51f44974f95911e403a7d0cfa1136e3e5299ac541266a40dab25c1fd03f23b92b24cb6b031e2db2a16cb8f173650b27b6c36106914a5e94b892ca8a7373477253339a26330c9994f69952a3da4b239453154e3db2b23c3612c61591601a82e929314c866639320ac87525c68a563fa14258fab20d28321f558fe83f8ee500fe0732b1ecba303de2e92b1dc23125fd) (ReplayFast.packedGroup 6 0x4292961d7e92fa224a2bf4d7e9062e0c54706954d124e150434f96b52586580c7168391126938b60c3846307f60a841ed96c912663cfc49a911d2aa6388471693ad1e8a1f447cb826927863bd487983c8acbf3ba42598f992cbe17fabf7cebb1dce1724a6a57ed922254f43f757e9afd20e4449a57eb8b9242b2bf4c9352586118c221901ea2930ddc1a552b19f32012c8d492b124324522866d10321694526496834b22920d947ff918107da433482e4e1d9c2a387478a4ddf80fa377abf3c44520ad5f962e1914ea2b3424c0269158afc7110c08581d4a863110ca1854af970652bcb7257e187c64412b69c3df2da543ae7b890eb2ced5f7e2e190849eb31ac47ac5759925237ccbac57d188ca5f4281cc92920725f4e70a8e1d05c144fe49480cb227d4b0e961839112694b0e79f92c31266236c412888922fe209446d89292a9a249cbe987f50f0a243c79f83fb030e5e74a408935223a110ca759478a2c724a409d813322c63b82961d54d124e5f4c2a6869f1e7e0fec96196b51266236c412888922fe4f0c88e57d3afa60e4449a57dd86f20d1abedc9331ca6395c2e494d522d55f4eaa689271e7e0fec48697d3060e0c5420d84152fb624a449988db104a4eb4a3b94810fa253aca3c911cafa7118cbe982a106f20d1abe9c9292a9a249c15084632ce21a7c79f96b51266236c444882529525f4abedd5ad2a9a249c34f8f3f0a825ad449988db104a5f669d694a91f2d5f5e0998ee0afab24b425f888f2c3e45f2be9c1871e7e1df47cb93ad06364e2c49a52b380964acabe8c137046e555abe7c469121a24daa87c8e70b8a543c286869d1e1a3e3c0ee4f7b975a3deabafc8e70b8a5d7caef4f4d8cce436abc3d4452f0d3f668498fd8adab5b547a6533f8ba216fc99f57cd9c9e172c7b057cb910e1c14b7d57c9924e12ec2ca91d8af8f166c05a57958efe1decbca8f8caf8b3c4441490b52f2b24a43589794af87378c772562393be588abe0cc792ce95efe55f8f64a1fb1c1487e5131ac8244c4bb657bda2463102aa2c2372a894e7e9cf83e32a5f54bc8be57bb8dae1cdabdcc92f18aa448cb6255cd8ec25732bdbc35706ea0d32bdacf091de656eabd9c5210f893df67be948eaf6324bc62b91332e2d5ebe2848f66aeff3e14bbf524b853a492a7bec6d1275955de9aa9576abfb1ffcafe4eff9dfe3df2bd6c70f122221e2bd5c7c513ae1f0abd4c69d2cd15e9e48885552da15e967ad972ea43f061ca5656c191ce5b02b94d2812e52487abd1cf7b24815b0628596c09ceb4d8c73a90509e0b330c7824f21845e3c82bd0d44718c55e7e6628f04ae575cacadd57358a125cd283acad320ea2b42bcec5090fa21edaa1dc12928755e6e0ce8f9eaf33499407c52e9925a0a549744f618c3e4c643244f739ee63d82843c501210d5e5e90891b0af2b24a429088171cb65b62bc9c9d72821475e285851923ad5e4697b89ab20095e3e4d59160af1b0a34a7f578ba5623e6ab46c8272d195cbe10f81212e5d5e267b19226af0f318cbc2cc792cf15e0e653928aaf030c1cbbfc35906915df67cc8f9ca00b0c1c802577b91ce5a22bbcc43301020722bbbd64121f15b1e21d96c6a20f08a48835605905218cc2df85d12c09578630f95e0aba35c14b3d95d1250a50a4b20573b82425ceab49c1212d255dc661f9770aeeb59cc770571596f62e0c7ba9714aee732d4663516f91e645babb8d0f92e0a59ec8918c5725095dbe2218187294e06d4a39576d96f6487481e9640aed759b47708f93833e3e4a971c8f325c55da63e887c6aecf10ec21691f6ac3358640f993f0aecb36e40469080ad2f17d4b4b8f109f2708ec7c957639f2e4222bb0ce531c9a523abafc64f0c915a562a29694aebb4ccc69053419a3a51e468f53b991de4ee27c1d4a11f063b82930d1e924c143ee485955d28fd404e8869012a4970c448e84f679dce3e5c8eb55018a923904a804ffd8fea3ff28add15b12513fde0d08dab1fed4af634f92bca5b71c1c29f92daac0f0634b035241a4823d9a798cf311ecd490e92092429ed73cc49214eff9dfe3daa7b9ceff1ee559d6b3a924aab4759d46505679acea327a78dcf1b2cf148d691a96789ef72f147bd567796c259da72ece5d2b4556264869588abcf579c49b5609831e582284ed06d21395ad6b5a8926ad1b1decb4656c9ad9224dab22d64512594cd62a69334a8e3203c4979215102251c482e55f388de57caabdd57b1251482e720920aa9933914a644e799c9239e2960ce45258155360c0954ca1634b448584e83831e1902b2bd2d107414e361f4938cac9313fcb2452f5a5ea24c2969c70725a55086a10892aaa97552c4944f439f923d0a7a5d0931e9537a66f496569ccb39947415283a50643ea990ccb3264151ee49480cd28f5483603b920cae4f2b4c568972726815d6e7e4973eaafb0c1c1ae9314a1cf439cabe5289a50a4a2464e57599f223cca8b1c08f22c559b614b966caeaf01ec84b5755833a067ca0a530f8a3e4c3ab71c0892dc5533e40194ceaea70484af557518246047c7705259a4b243eaba7c28d06c2591c4d39632acdb048cb36574d830e06b40ee574b8c3e1a62ba4c1d51bb607727fec3631ffa5a3aba3cbad250138c671895cea1cf023c8735745994e32ba7bcc3071e75487e90f8f78ae8706641189114ae83)))) (q (q (q (ReplayFast.packedGroup 6 0x17243048eab219a43129e3c93706f224d49e38f1d2a854cd64938e8b266a5cd27dfc9270ffe1a7c25f90731266225c36b87810ef64b5c1bc846328fa3efc3b687770a121e84b1656c9925a553449387ff0d3e12fc2a08933112e1b5c839877b2d924b5c87b96a720364334a3b53a981fe3b92b50c26f234158b687b8ee6afb341fc17995c4afdf0494878d2a502cd5d8e3bc97a6b0234de4aea8ee6a51f1a6c2e68604ad37142c324531784564c5ab0cd7d32c3153ee2858f60a25b013489652f3a8aa423a73dce7b1259585e3bc88e30f9e585a8a2c23b228944169ba969127f14e7e9cf890d126d3b16499892d0dae3b12848d04d21214e7e488939f072224d29cfd39f220a4bccbe88928a20b24d4882892705425f3c435887107f6580c1ed92f312520de4026834b2d1e24cca7d82bd056657b47e88f991dda5a6a882c92705425f3c979892906f20d2cb478933124e1a7c15097cf062221ac43883fb2c060f6c183831510ce17c41bc804d220a53ecbf082bd056657b47e88f99251e3bb4b7f92cb2cbe604484f8ee31d561404bb156df925a1ffca7dd4fb12594e7e15092f312525f3c1bc8346a20b249c87984b9220a21c49cf52f3921a4bcc1c88934ad931e843cf8ff0b0170a849598f9aa5e75534be792f3301621c443583fb054224cc44489270d3e5f842f881872d924bdcb6f83112c060c4c1ed83df07ba43c41fd82a12c060f6c1ee83df030e4bdcb6489331112249c34f85412d6a5f842f897ef2fb224d2878cf9925723bb47e485ff096643c477196fd2fb224d2b6fc1871f3e24d2878d0f129915f660c38933124e1a7c2a096b5300a554c22191ff02165f64ab797130dae604c90c96deafdf0fec150960307b65a5429086b1126622242a0869f2fc217c4774804b2fde485440b962d2052515415b94c91dc63bb48d48f98afdf3ba449997ef0b92170c7cb8ee30f8a1b3c22296a12fb15fbe49985ff218a4864bf795ed2751604e49385410d3e4044b535811a18a3f249658934afcf24d496581071f92427caeb93251d56599c7cb919b233a5154bf3580fa8b260361378ee4a5e724b449986d72a9a249c3ff887125e5602ebe78315203e110c49a53fda7fa3b8ac04d3f1214a462a700d4d52305508608394211c02469ab53c9270d3e5a9ac02c2a130093b16493892d1d8a12fc8fe4ddfa0fe377c7725155a2ae27148aa55338ffe12fc7ff55798d3e55e28ddc933112e170c4178fd6aa6f24dc31b9536a2fb213c9d85453926a042ca455163925208ec02683fb06f2458c799946528a6059a961c137258541aebeb8ee100963eda961c46b07b56016c0292c3126e1df41fd893311b624d4085906b258660144998935021624dc46d954d124e1a7c8be877d1e7e0fec2a096b5045e47fcc0392d128264594b42818f2e26420c0ee81e703d23dfc958907f008a04dcac18167111208740bd8dcd2fb22504ab48319237541ae494823b20d64b44707941322d24594b42818f256250cc0ea907f011e54ccbeb9672a0d70fec9618933125208ec02689370efa0de4a8d92051c12458c83556f382ea3b928ddc37323754ac671092b0b00f24dc493822f0a821a7cb5a8933126a042c46d877d253a063c31b9807269a230ca198f2303aa51dc0f5903527861f442c996f2b00f24dc3be951b12656016961890d126d600e83f81a728696006022905cafff501406f95d8aa67383ca9957fd926641de4448825210938be1ef83dd214a40e4ae28e2f20ee45aabfdc0d901be3b9281cc3c3077e2502958ce1523414f1e49684bf0ffe1df449988db112e5e748c093c721ef43dc49957f982e625028c7d18f1dc943de2e4916b1d5618228becf3f2a9a249c96189370efa24b43ff893311b612fc447917d0d3e41cc87b863d2fa95fce3ff877d12663f5c46d85c92f3a3b9a762c92d097e1ffc49988db112e51dca5491811d8a42b2a70cfdf1d6a415aa8dd51b126d4f261e397b4a3ff111c11e91feafd337ec0e1529b9dca3dfc02282e0aa8708ec7db50f1a8aa56c2b67cf8d2d9d5f5e09d97d6afa707ec0fb8ee4a5870a8423192c32fa643c4aa1929b126a5fa4494804d0722580c9e4966b29c14a6ebe99543126a4b0cb01839127920aec1a557d3afd20de449450f1aa864b0c49997e921e2118c1fd8929009a5f4c49a892712525d3c1c885f111125f841c889272536580c19d8f99032251649658fc92fe543c6bf48379125138361c896c6aa8724cc79f892d112e550c25f87ff22fa1c3c96197e9125224cc49688971e7e550c3ff84bf1ffe0c5c026837923020c54b9a90292116172434f84631c1a17c48398609220642d47559184aa87118c49392c3126624b444b97e91252013479f83fb1c1a1fccaa189271c1a0cfc9615543afa624d41c88927125a580c19d870f22fa4864af691af1f323e440c894589c1b4b0c18b8e0d2a8643c41f78933125a225cbf48929009a3cfc1fd960306f25fe41ed92b1126a0644a2c9038aff30e4449a52cd83224b32bfbd0eb2feb4d2cb8452c388c64b0abf9c9271f2246bc90c80330bfe3b9403e909ca1e712e48fe8e7728394b0e15092c32fd224a4879893325865fa44948f3f125a1ffc7e592f2afe304dc1ed50f3a1e659ac1bc947d055e53fa879c379068d4b0e9618926a9d353a468e4f4583264232716c4410876) (ReplayFast.packedGroup 6 0x48541bc92faa993587ca648ee2a78f0a849e3552f925a225ca975671924e1ffc25f91daa52724dc46d9292a2c712fc3005293a5264592b3fc7792cfd4e7e82e8e1722e9400ea2a874522e95f767cc97dcae971ac4ba550918aaa594a96ac6cf25a94f1e49993c72122400c9cf4dcd926e45948b4818f28654e7e4948379009a24dc46d939f07f61df4a9b8935021608ec6e692d107264594b42818f29d6420c8b18f7f04de0b826e6c93711b61df49cf8825125254dc11d8935021624dc1fd916522d25a140c792052956420c1389162a00708bcaa68933212224dc46d939f20064b446e6955122ca063c8b4934d126a042cb8991ff11da23a4b3885410d3e533c9e3980507f650cc84181e703d23dfcc0391fd289e1a7c2a096b5126647f42c993b127862244a3b90c50daa1724b53544fa762468477e889104de55a4a2796b51266236c49384bf0dae47f4a3b917d2fe5513e83f918b289e01141e68dc902cd601e90c84bf2242513c1aa90a4a3f310e48fc4dcda1221df449b502f8d6218dcabc50038be2424449b83fb273e59c4aa69003205e373447688e9126624d413785410302042c34f94cf253a601c117863d0c7e1b3c36a94331dc6079c83f84b3008a47f4b5397ef276222448084dcdaa3624ca817d09112664e7c801893707f64814a8d5003a1221df449b54d9811e0752b2fcff922c95e5681a9158ace355344935029887e0772961c27124095d8e819924ca123118c84854cf912a533a848d0912ec624a411d818707f624d41c8810b08863ed4a55908304e2458abb1c933278e5d8c9619091124e061cc0283fb126a0e442f891ff2216110caa988892fc23ed4a56956f05a2604c90c84bf2242513c1ef83dd06aa57141179430a9b71404a6d52c3a5860e4449a52c3a78e42441fd92c307ba0f7c1178187126a3ed4a18826f23fe586483f95c5008a0dcc8145091aec6249c9e389332122118cb359671072224d2b38c3fb031a59c4bf088890be21a7c9cf86b12af224d4bca8379222258bcb2f94d8af2b18d431990950d625594bca84d129b159c6494804d06f259c411a813720060f6c85582b3057a4444817946505c257b418983111b9a3b84c078934ace30de4bf088890be259c434f939f0d324444b1794d92cbe24d2848c46321220e4449a567187f615042a689292ce20de4b01831306220d2cb4e839112695a762a089290a9215141ed90b5057a57b4b4e8ee0a1234f1cbb1892721224134bf882350d6204dc494804d06f251946e8504d87f64f1c82686b1125251f4961504da73e5d8c493869f278e42441fd85f1031a24cc44497e10d324b0c31b863528fa24a432f904d242a4714022804b126a3e7c885965f1f3242d4bf351c5a58640a4159834aa09b24a429091f528aa56c2bf8c7792d2a0fec34f97f10fea4e7c2f8818d0d3204dc31996812fda24a490a9471009a08dc15982b7209a5194a7f8f7f238a3e62a3ec37921560acca3e509187f615042a68929009a0de4b3890290696580c18982b3056a42441ed56d386c23e64a7f5763aec65f44494561985c60ba4b0c4fff84824542bb1d763072224d2bb1d805278e5d8c4998fff031a14743bf8eeb06c2506423196d325660fec49a924b1dc25f5c08383db07ba58043bf8e491c82236cac48445295608bc97456019c1a5804408979b0a9e118c35886352dfa086c90897d12aae477c11c92deaf373ed422191ff2f365154c079713067e1f1ca029424ac03118c775893524965f5c7069600a84b1f4ca1252e9a0fe50cabb1c3fb278e0d84c028fff28324acc499893524965bfcbb192e92d92236c97e863727715b269749805278e3ffc49a97632566492cb7f83fb08c60d84a0c939f1c1a5b24776813325965a041ed8fb523fe529cc0781b929e54bf649a8fb504de41fc1179430a9e75014a79580984de0b8c17056c988c64acc92596ff1f323e7a974d805278e3ffc49a92b324965bfc1fd84630be224cc444836128324ba4ba796c91dda04cc96583db1f92602446d88252796154c97e5809b00a3ffc9e389352566492cb7f96c908c604cc706960188c65b4c1b095572c0208ac11c9808a5fb24d49658fc9020e04cc77689332bae42143678ee3223a599c25884cb0c0639dc30b9113046a4bf2bb1c46306c20c543bc83489fff3ffc1c889349fff118c9e397e107f63ffc49988970dae5b4c9598361300a24d492596ff2ec65b247168133020e4b2ca4d851d07b63f2415f8fc52f2e447422191ff2aa65c4ca4197fd1c5e0f0cbff95ff037e06e48d94e2d926a0fec23185f11266225c36b8e2d2aa624ca716ce2d08c624ccc058eed2596563c7e488272e7d38b6b648eed0266041c96583db1f92520cb0f82b92e7e42d425b8e131c5a424cab5948b28420dcc1bb9038af2f153c31a821b2f2d5b26231980a9c5b0ae41fd84b71c26424cab5942106e638b2749d30d1d253ffe9e3836108c60c543bc8348a78f24b4aa689270d3e24cc36b93c712665534493869f0a823ffcb64839112695b26aa689272d92150434f893325da209476252ed924e118c2f88541031a1a7c49687ff1266225c36b84bf23024bb497b90f72aa624d287bc9332ade43dca474fff926e209476253c7925201349e3892d124e1ffc49988970dae12fc7ff91811f7e1a7c839837908c651f42f893352116)) (q (ReplayFast.packedGroup 6 0x3e5c3be91d2af5f39547268e532f5d3c6e78d8b55246a3dbc597897f16ad471678e81409e93249c78c8f48aa1f189ca875821b04224b2be2c8272f895d7e310975ea69b4d3449b53a9a75224aab94d72930095b4e14696d2b00706bcc014f7d92621ffc7be506ba0d624aabb7d76f126d5a063bc9680b0570e44c1556d99e225b629a2ce4726893d767ae91c4aa4b36a4a9256e59eba5b92882d105126143364f390ccaf9b395cbe656d18ef25b429dcc78f277154067229500a8031a7ca00581d9c966072b9ace412e693f6e7ed8932aa87550c49556a7ad4e24aabf3c2a12fcd4e6e403939aa39347244964e0d9c1a24da7accf5912515f8614797e0a61f1dfc9875005a00a24dabc8d791126d5b1eb638936abfb57f449856c1ad8224c2af0c6b12bc15d9ebb38936aec33954bb0583ba6b62282815c937205647c27fbc93722e2278c8b25617ac2e24c2801d215200545568aa8928a65f0a8c99754cf8d4e533a906c185241945be35b916ead2b1dfcb4a549b8efe526a6d3cda71fed483e9e7920ea63b4c7465d583988c60a54bc058379b6a36c49c158359b7636dc9c1530bafde4472c0cc92b02424f9aa13c2350d620752c18cf19236158e69ab93309d6b42ec46e966328dd603e27e980eaee35dc449651f9843a47e27f8c89511b2409ac11d823126145f68be8936a02f3bd48a555f991b257e2804c5c91e5145de9ad887ca69b4d34a2f89e922d9597eb2f89369eab444c8458f549f9f24bc7e7895d22ed409e353917aa65324c404091eb237e37e470f8ddeb02f41b434f820ead475a8ca58582f926a467c4ba919ab04b34acc12892b08d65d4ac05c933104a602ac19c88f097e4052c12d825125a223cc198d2b305e1e3c150877d12621e642359817265224a449384bf202a24b449384bf0d3e150444787970f2a3c4448689e30f32409c8049215202e3fc4be48ebf304242b431e8eb50d3215ec3e05401a0da5002c19d83312556076785888f303960ce1178d2b026e11ac80c582f925660bc1178d2b026e11ac80c582d8eba4732c14c6170c013f561ad83532b1560be3be8795304a1e5cc17892f1faa34ac4958125043260a27eac93106ba249c9e78f11125a1c147e2888f0d3e12fc75e96ad1cf63b9c74585491faa24cac17cd2b125624bcc12892d305e24d41fb982d126660cc117963912524b4c7f5954d0b863f144935639b04a24b43be89310f1e1e6469596393062424ca138f2cac7334ac49380812c72606498591deb06724ac1178d2b12566094496893507ee60b43c78799306660c48498f2d284f0f5ca138348b067086c49358318f2e1e547e297350b863faac17c219125634ac0929828b05b042c49a582b88c6110c90f582988d64b6298eccbd29a64c72b93caa9124e2af4494905b27ea2d545ab93792fae5c9ac13c929215a3b9c28b9156a65311ac99458258f1e34ac3be89310f325022c11c25d23d560864938ee32c3e434425a8ebd215a47627d4c0451f51607e3529456b03b17049fd581788d6605ac0dc92906f20134a3251e188b24782c0ccd2b07ae509c9945817854259ba9a2c5d1268945e64db9178b02b05ac0bc8f28ac5b3b94952817d1e51519e49884370666519ab9ac7111e22569a96dd5a725b6424ca4a892eaf4f1de4bd35713830e5c4aa10d42112694ea68319113008a4ea2845d1131b8a3cb299ac977232d3efe28c91f4ac630d74b1852eda5da24da974c92f0802013497495b8a1ef2094b3252f79266173446e8ec09d8b243c3c792edaa6e27a4a09517391ba45ca7edc5cd11ba460a930cd5524c152a6a548fdb22fd508613795b0a9173dfcb0c956b80fe5bda9b2c5f126c9602e85d843322e142860c082192141423e4979215211e25747e751b3913624caab8c21b08660634ab855ff831a10cc6fc4ea79d563a9c79452f38f8a4bcc3e157ff8faa1f644a14e2f888a23bc8f85715a25e324a718ce312e295b968e296e4af2f203c8274e2da06a3e3c324865125cd53ce11d9432a94f097c16654758c5651d297ecdf11bee506a840d49323d6387c7728db11bba4202b64c92f2b8256fe7728f7f04de56faa12c2ed2b8950167838df8a5bf0884ab85211821608ec0f0555b8b9a556ab7ecf0903da53dabcdc92b024a0fecb53514592560fec0269144a5d3265c8c65601925a1b5c810c92d110e40828e0c9330e3e54f4befd0b52fbd3eee7708fbb2a4b50dca9254939262524c8e057f7a46624ac5a18b4b2fed4da65c1942d173a4da2b2dcf1d2cb55f5e0ba892aa49752cc3879036a5674854408834caaff2004abf4dd59baa0d1ab6cd0952db14cfe721933eadd35ba449957e7a9660a347cfd65912594716b13923316965c245c290ff1c626012a3ec35d29fd37464448876abcb24a41bc95e4afe31ffcbce504d92524ec4abd51c98eba4722b94d21d2e5149665c79258ae4724a40479722ad3b249c3ff9072af7330fcbdc580f8a264572bf7d2d12e7d4f3e1b393ceade724dc7e9890b22c95ece40897b2a7072d545ab892b27065bcabf9cee1215204240ee517d8c6e45b2834c7f70f1e41a2799c929009a08dc1bc8f32ad4f05b40229062a89f4d5caf7539b8d4223649cd580788b611844a053f7843606049fb5805ac4e48cc5a59709244e416cb8a8b7b243a40f4940510f9b6236cc6da910ea5f7) (ReplayFast.packedGroup 6 0x10a2b3dd7052cf65944942592586c253fac91c37f32430ff48a85823b06e5754b2555f5abea608ac8fc92b009a1004a345485a90a5792ad8c93504e256c2c8ec9370f2e4bb2903c63b240d646e49582372031646646e978eb22f24cc2e194770d9a3b8aa0dcdc91b82506a8f0c43904460d6c8f05915852a118c1ed591388d6559ac88c0812131643e4778ff322d938de7228e41112e12dc8e54e2b925624d41fb98dca8973dcc2368efea9732b4c56894d12972512a8dcd1eb237238ac71b590da9661f941a7549592560134a4a590ba6b60fdcb83590991123ca2c83d0352bc9641618a877d22c1640e2339752b2034cd479658ff926e110cbe78187200963f61c89894b1f7315c497924524925b2ca2258f9a41a5052c7bc2ef284963d609093a0ad5f20c4b57553baa7624b2c79c03101695abe79588332d5d385e9aa908cab1b563470b905ca9b360fc47794d8ac670d841469632b1e304847e358ef904a4372c76c46b2745629e4978379314d4d0e9b497109ff742ecc278ffb2685418644386cd20c163aec1f841322d963a62cc880d22ad639e0c081eb03b952de10c94b6b1cb50dcaf74e699cbe39a430158e3a79e4c52c70d2ab1f395a764968927097e1a7cb6f969d2c3d62c6c58892aafd7249cc3897eb2281637e49389330ffe1b5c96297c926023b9a80bd017263963764958935223a3ed470d98acafff5ffc65d58db821608ec0c094dd2b82075405f988ea55b24c418792aca59b0e649665247886624ccb468930a48b4914923965118c56366b139226b1af148440b8590b0df042cc4d57cd8d3a143447397cca8d324ac0859468a39347243ae84bb30dd52fe3bc94beb1ab2d2cb8454db924e1fd42a394dab1a73d8cb138abf0a862aa2c68c937060e5432c67c71f241563363be9684abef02040e497792bed632e03c91b4a8bf2374a2f8934a047249c8569022b193060410d820ea2fb24dc486917c9cf724b4387892d111e39eac63c80f0dce1efac35d0f930d563165cd8baeb187214442b8942a2c7223c8b155d1a16a3742b8bc92f18aa448cb8b586bb0d65742a8ac9370332625273dc927125a1fdc25f96ad1cf65452c60c89d0d56250aa41d483126562fe788961f2cb140be96b902eacfb5754b3e58bd921a43da910cb7b207a4882c5dc6ad22bd62e69139726b16f14342bc58678dae619aa78d66529e261f2a1fc6a111fe50fac5ac63722e1461685d966323d53fbe4448feea01f222480756e99266236cb7454279252454c8ab9035284d520e7e4948313d24612c59d35b07f6403ab0ec6d32c3962c607f81691fd162be30791b6b15b042c84594312fc6376c7aa58ab82165f8c0ea983f22d962a6085909331063edcb834ec78dc63b1c8c258a7925e09c4adc589bb13624aac52c69f2cd1628e4868936acd317c4b3458a19f9203c42ff589f8ace1584844589d9256041cc4dc4011e594d4e89793529f3f52cc14982a71f3d62664869658aaeb22242f8869f2ae9625e085892ab12b24dc221902a9bc342ec6f055238872548ac49c8890be23fa43078604a93f3e14a4f577daefa24dab45c4b52d15624665d832d1979623e4978f7f080260049f6588d9efe09bc78a57378a125cdabadc1c9039a42ecbad568bad1624b26f4cde92341622e44484b323956226c0a958b128205fc7945269a4d23d2ac34c2e330d1621ec3a81cd1bea37f47f4517b921e221435087f911b245eac42c9290b32202c8af5883a1264d6c79652818b9a182290dd21b207a4a02c40d09322a961fe12f9254a9cf615c49b4e079c0e539abffd7ff197961f62f89578b0f758f489494289f831ffc7e05879a5ae4fee44b85cd27f561de39487270bfd578e79595e2a5e31e5c97858759bee37c47f44fa9925605b47d45873880224d2a30c4ff28c161c625f85feae6f164c3e89736a75358b49d4557b92524854290957a9d533a947548648b0df274c89c586d8e1e5962c35d6512e0961a612f9188aa8724ac09d80472a85619eaec961ca18f24a440b8f58a03760ac49a51819d56460480d90c6b0cb24b446e85cd104a5cfab38c35d26fd54cea99892ca5df249c97786a50a1a270cb38552f896e54bac31c77d1d8624c28ebd3191f2e475c77350aba9661c3c38290ab125d549601695249fd324ac889895d1fd16186494852110221ac42aa915eacfb4de4b3e9382a7af06349eb5149851a45227e9c90b0f361e747e98f0b2ab1617e2f88f1d2bde24aac2ecf1d0be224ac11782129c73425443d5857904a615a719d14b1de24c72702ce051c6638e44a04f559eaa0404772585b92661734444984d1e163802bcbcf970dca1de4bcb5859810257fab39c2a92ce5615e46e8ff6a677227444f933ab0ab3cac49b4f5b926e3d6cbc75853912e556ac28c46b2ea54a4e49b87852525613e85d840f22e1613649985cd11123b02c25c6950d163fda9f6d3ed1dc94d76a1b9040a7b74f6c9ae5849a8661efac23d83521c9584e4998f070102598cb09983d29514b9e6ec92e6adf35be40ea555baab624cabc1d4ed2f063312bc9c5190fa223bc3be97932a2d438649b882521c15a3638a968caf1f24dcbc790b8b08b4434bff9492b0871ffc25f88972f75472e96b85feaaab0864aaa534d88864d328bcc92d22f2472ac20c18104364fa2c1fc449126960f64988e4d1ca6))) (q (q (ReplayFast.packedGroup 6 0xa4cc0e893708ce638449a581da5a24d92bd2cc41125624dc2a685411252119c2af85450d2657b4bd295ed08ce3bb4c0e8f99265a5cbabd2d4411dde5e94ac889329f2b3e54aa6892a9f2b3e5448699391882223caad88251265556e9b287232ab53e565a18f1b1f2a2aa4b1397f7328a24ac5db8f312e223fec91e8f951552589cbfb8b431e362edcca28f312e223b14312892b27ee11bc9eb9857126548f6c5c8b2f02423c82c5ccaa92c4e62e27cacb431e3624acc9c8c411f2a1894315923d176e3cc4b888ec52fee1a947b18abd287204e409086471f7950e631594389f2b24ac7ca8f1d0be208bc9004f959f2a64e462084bf125608bc9008121303e24ca7cad93918823e54486888f20ca55e411a89352c6643dc4994f95b27231044958929046e3e544128932ac671c143918711125e4e641b096330f3257f47c28eed2b1958ce4958705125e100438786a5097e223c98a8207201a4f9cb0f9633303956368068ee2ac6717040b886089f2b24a4486892b326a4a8c7ca9365125e4d6ca598379009a58ccac682072eb14d0e91f9342a3bf5c447985343a6863cc2c9ac88f12161c3c43b4ec5971250b2c9cd93916863c6ac9cd939246e3b14c9c993523be55344955935a47a3dac9218bb7222a2e24c9a98ce9d8b2e1c91f8f6b24862edc9b491151d8a24dcb2492bd157e3d8c875892b165e61447b48932a4171c649054ec5ac92633c7629115257a2afc7b190eb12565a4c5974ec5957a3d8c875892b25c22cbaaf6c02d026a0a5caf656499552589c875892b165e4b84aa689371ed224cac3dcf632465633e49b8181319e119cc3d8f63157a5d0c4955935b26a3da4499513fa16a4a7a79cc361157e2af411b9557026a04c47cc8f9b069a505405f8f449ff72e247fd51df96f6477c7b58bb732723ce48ef8f6b176e64e489f974312553ce679c8f6912653ce6495950d925264ec1b086b10be2060434d821b126e119c97092d92cd204d47cc8f9b282a3bac03b8f4503a647c4a86893325a242ec9239457253e616c79c869722b55d0e49b98f90302086c23397432cd204d47cc90b312665994ca0c93525a25df2c7cc21b2f9e2444c7c4ffb970a449289fcf69126564dea1b92d89ed32434412929ea3bf086c5bd9939328a06048ef8f690c3e2434bfb8f632c4e2afc55486b130f93da649b861f043624acbfb8f632c4e2afc55e8aa90d6261f4c9d97cf31f1477e8ef8f69326e4fdcc2e913f08ce4fda89fc937125663c459790eb1ec6589c55f8aa9227e24dc31287192a3211bc0988135126e24c404097571f0a50dc4778ffb2be944fe806920b227e22244994f698302086c55e8f6321d624ac597822f0242084a905c4d1241544fe795846f21b9477e0c096371255633eaa6892ab0f743ac49592a1165d63e696c9669026a3e6c7cc98f8b26b55344955939925e64e47b79235246e64d4c3d98cf125e61ec146993532723dbc91a91df12562d0c89f90eb1ec62af4b198207323e24d289fd9451712490c892942d170a44fc49b890d0c560a347b196271ed22afc554879932825784b248ec4a27f489c82d9835227e17c449b890d0c560a34af096532e4e4d3cb23513f925244fc1bc988f1269633e5bd8b87247e490c9b490eb1ec6589c55f8abd15525d3c49b92bd222b2e3c81e98c4ac8f6504b234ec590623c428efc28d23be119c7cd821b125659a609892d8b0f764d4c9c987b125e64d4c9c8f6f246a477c10d9669125e64d48ef8ec5043624bc0c6823122293b1649b8ec5126559a65c7923d0462060481e9243175e2e6c5c38b8916f643ac88a89370c56589c554869d1ec62afc497892b2cd216042c198cf051a24dc315962715523d8c55f98d3126a636c3c7983f2606578ac3dc929157a3d8c8758f6f246a2e24ca29243285a4da4c9d8b7aad7f5afcc1b95d530f5445623391152da604c4495593d84be47aac9dc911212164fe3339736b26b64e47b79235246e24bc8ef8bb71ed6651491e923f21d62e1c7b18b7b157a64dc497828d1ec62af44958131326a04c47b18abd27ee0d0c9068ee1314e24d2c9cd939125548f65c79237207a48f2ca2d237171248fac9cd939246648d491b9945327e2cbc090821f32764f94c9e890d29ce24caca2cb7b170e48fc92197f726d1650e7f59412b283243447795aeb27f24dcc9ed2e1165d64ee597892b02423c82c9cc92f1ec62af45979335126964de1189200b26b3da4ba78f852a3224c28efcda50522549449552979e362dec91b8b87247d4696aa492b123493f9610c8fe4a263487489857b9af7224b2babc3092ead44264939109252e477ab91c92906f25c8ac99c6110c2a4432818ce6b206149669b2892ca26344c492c572392520134b9158f3a9661c14b18892ea5bf4b7c11080f31dca3e44c79546f810251ba894d4d12e6644a48745931a78e24c2c97c07501160c240cb91b4a2a3111c8a8513f925208c489f5351925605f49a84e2b925608bc0cc81371c554cd649584010216647c11d804d26694d46495823b26a15a9647396a4b25b3c6401b85feb1fb63f449b592b8a4220443df4e8b924e12fc74554899a3a347c42d94892cf964a69b9892aa9875ec4a6197049d4b3a9475590c4b24f1e6449b503b8e2e1e4c183903b0fdd3cee2a682089b5736ac6d28f851e754a1621984630722) (ReplayFast.packedGroup 6 0x48aa97bc933111217c434e88dd104a3f6c97b8f610a0e5352736ce6d1cd662da934d269098d3a564988e952d355d6683f9432aecb36c4bb254c58e0253129f7c78f27dd563670491ecabfb4b441e795ad21b943de9e3892ab08f488cb208c41125a5b14c2390eeac670c1c1ac978cae3b2e3c81e971ca9db53b468353e3af0a4f8cb3c4fbd972e50e681e922ab0af2dec71853f7888210ec4a052e7a9865dc2a26c081289937966f292e69d8b17d443b505588564152c5bc69d316d5bfe49b96ff2f2148f62339058a0bf205c9c353a7826e4e9a745c92d1d16417a9f7c7f727dd556e62590f8a65b08d43588208afd324d48d089ab233561a6c34892cab2f24a440885550d62565a6ffcdff2fd163862008ffab23342ecc8c5809880201341bc9808b03b24bc1468379311d53163669290ad775aecb1450c19a3a216468f531b87c66452addd5bb263624b4899892e9e133c2486094c4a82724dc3ca9412ae975f04b2896749e735e24b78556b83ce55aa6e0d7852cf25946b288c5ea31b3c544ce918ca8f724a41bc947a9b9337246e09196b09341fcb1490353091416e6e88932ac6b04b410c8214a10f24c43c590869d47249c2a090a2a58f44c4b624dc5925604dc9f38dc52b5559de37287c0b14f225cc385359925e36bc6d69359314d4966a59828d24b1589eb13967716866362904d2152412269c1a55059846e0822848c1bd038246c287fd43704364b62923c4672b6d48369e994ecb203640449550b98b42457aacad6f12e8d564eac9959523414a269448caeab6f56dc14a828d125e42e47b48932a1735d5414a95b7126a110ca0a82971f323bac146892f06c242e48f8893321764b44444929f12220d3490a908d00ee483481a8929248e43fc2e18ec12306424433f86790cf6427482c92c71d46567a848c9331112617cc96868904365d0a87fc9292db23b8c3448e5aae8724a48d880b50a82166c82c55b7a7ae24aa86bd1f112664b4486b52138be25642b38c0812ce16286c5092129c635bac81e922aa9db53b47198cc29ff724ac02682371be54eee7b7987b24662cbc55e8aa7044263c29bfd8d9165e0864c788fb992522af4a058f76ae4f5c249a58f629f433e8449355cfade24d2c91157a382423c82a86d35b07f621f2c5cc93507ea60babb4c5172ed14d1e44b9346a44f24c447391d2aa5f54bc4965495925608dca4a594587ba5482896d12d22b15096a1282f720fd5f66b8898faa84b5094bec57f79eea50b2942c443030e4a12c7cc81723e95736ae693189f2b2e3c81e90eb972e3dea8f2c2cf230d3d8e7b1967716865e229a1d62312614bd64999591296a12dc85a59299ee25bd4c948b2eac471b5c473962325e948e691c9342a3bf48dc7ba923f285a477a78bd87b1e2d59e663d9678ab4731ecad1567598f659d2922cc792b45511ea239244a437511c6325445a88a491278dcf1b170d48d691a8b869eeb48d45c45237a46a48da9fad3f51ee9488e9fa92229ee34fd45c25627ac4e3dc2919d62724653d8e7b18f70b15362a4495588b9c82622ac56d8ad12553d767ae921aa7db4fb44974f559eaa24aac87d90f126d645ec8b91e4a93f36bca4f53db9c964f6ab94cf5d2e514bcebd592f2a67f18e499f50f3a1e6249ac79c70f31e549ce7668ea13076464c93988a4ad4b5a9449858e9b1d224a2c92c28d3249631e3c698c69f833f04496518591b64612a2dd45b125955ee1bc957aa01f209480757979cae5e5ac31c78f30c5614ec298932aa4b0a44a9253459c964d12a80ce432a01416682c8928abf757ec49b5061a0c224b2903c78b240d409e44689010ff2409a94cc51b0c6a4a62b9ace452e694c3e311930ea15742ac48890eb215624ac7ca98f9126d43ae8758b2f1ede48d455e8f632fee2e24ca28b43244e24a485597cf0d2e1a0449598b9125e0d847ca89373272310410d954d25b259a4a868135171e50b47cd97a305560ab4a0a95cf255a01dcb938fb926fe02d43ff859b0af162e67ca893706c24c541888313286e086c96c50eb92563e549708936a15724ac8558f9525c224da855c92b21562aa4b139233246a3e5449b993918822cbc8759945317224a455f93bb27ea3fecbd18e312fa256dcba185f1111e2aa4b138b2f21d64eec9fa8b850e1e5eb449a936526b6110c08592d129564e0c5a190feae875d3cba1892eaf4b2044a5287eeb17342ac5549627246648d459790eb171265144958f95126e64e46208b43244e62e44958f95126e5e944958f95126e64e462097d1126e594c44790910be2153c2a9974f125e437485a8932af4b08bc10d97a52a1a4244497828d06c2119c95d83492cd258d2c5ccb8f285a5e8cae798b920b64eec5aa93f52b6e4e0c23397d10be2223c8a68f3902a205543878877126a4b4422194aaaf4b086c2329614abdb1f34371904ea15742acaf689290a825e947ca89370d3a17c4ba58e2aa1573e5449b97a5072224d2af6d7a52bda24ac11b821b2b054fbe38193eeabdb3e540c68936af4b3e5449b9939188224acbd2836108ce57b4855893708ce06649708fc526ca3f2496889351b4e5df2bd2c92932723e5449597a51882607438787f7126e20443f7878d0f224b84c3c8932b03b3e5449b846732723104c0e8315060e4bd4499581d9eda52cc7ca893708ce64e46208f6d052e)) (q (ReplayFast.packedGroup 6 0x24d408592790a8215242a28929216a08ec83d9343060e3f2cc2896faa4f324d40858933320624b4c6792792ebe08bc83d8121110e110c30f869d21264d0cb6983071db263f4c4a98d1125e4b4421584012f524c54b7d816724960ddc7ea5903833224d408599030a8224a411d956d0a8224a411d89330a8a152485a854d126a042c93c9093121a2374a8195071e9a1e647f5893120f659b477685f506b23e1cb8390cb2fb955b6ab6966d26060c4c18892a725914c0e2a08929088647c4bc792a7011e06d49084f4d8c3e1a7470085cd1e99640e93c975f045e24cc34e96d3320655b649992790c3e24d434e85f10b9a6424a2b956d2a225e4449893030a1a239c7c686490ca6577ab69c61f121a23bc46e88250d325b4c46a507ba1264d6cc805279926a066493c907b2c92588c49988e70c8e5fbab11c62b2c4624cab24d64924f224d48498931205a523c4995623b12a588ab24c92f20f624d48498933319e08bcb24507ba4f2189c49a810b125a41ec8789121072e0e6449988e725aa5dac49484d1269d4486878907b24f218a4315869d033224d4085844323e20c4c188831512665a34b4b961b1dd24b24a8850f1a0f624b493c8199126a042c2219093125e1004146893311ce4b54090822f294a059c8788149028e55249589120a1e35d2487852d58c52189c34e85f111121734a2b9511251e4ff485a92d4b1ff2444b40507ba4f224d48498931205a24cca47907aab6f56dc1a44e01926617c444485cd309a3802a47c6290c4e042c348868b045e523a83dc935033249e43158931088640ac816892d021624bc83d8935033249e43158931125a24bc221902b25a224cc31486270d2263fc7f7507b8c52189c348868b1fde54f483d5279926a49e4a2f8ed921ae24c2a2fc93521ae24b493c89350886042c1178931060e24cca2f8f791f025454c4197549db308bc0cc89350216110c8498933319e0484c418ed9205663f496897ca9c0b0fc470250d78d3a08bc86b8932aa2b24d4499822f02425452a2fd75f314949e693c89333206633a93cc69d125e5ea449a892d1fde24c493c8932a0f741ec1179882af5308bc49a975f21265ea409c986eaaeb59b47cc4f39965e4de479c5279845e435a76cc10b045e56acad98f2cab331fdcc71586bac8261ac64d567bacf6326ab93cb4b2e4d518648694e6a94b066497c4fbd971e3ef2b7acf7126965bd2c4cd87b2fee62649b98b2f1ee23e5286dd31921b552e6a5c9704b1533cfca264fef851a119c7bc58ff826e54f4b3252f9845e0852c4cd6f51f2939b65cb9438aebf1a14baf548fa12a523cc859900ae475c8c770575faebe5f3c73694e7126539b6233975f8d0e5d7c73689312c4624cabafd75f126a626449b8307126e0e4497c575f8d1239b4baf8933110e1c14c4c8937060e21dc96892f8b13308d4736975f12666264c7f8125121a5554a7358998e0a626286dd0db1dcd40763fe875b2271634e2a698d2b1ff39b4c678932b1a7243c9f7575faebe24bc11a90932c9224d2bafce6d319e24ca736ce6d126e2434a738932ada739842fa8fea9cdb119c4998e6d0d6224a4b6989352d2624c428682350d3a17c444485cd2ebe55b4a2b95111e523e3498157dd925e1004146966d3202041cbee56d3ada624ccc698307125a5e041498297051a24bc49a8f6908663d6abaac28d125e17c47b49754aa2b54547b498fe9cdb1a2473650d791ce14342e68f8f030e50c2baad4b32eaa435a736c2352da624cc73699032a2b1a742f888890b9a4a7c7b4956d28ae3ca49688199126a5454981901d1f3939b64998e6d1262239c28682350d3a17347c78187286224d2b23d647229539b6496892f31a60a347bc58d39266634cb6994a31cda3fbc488948f024208d4aaa4f4b91ba4ee27ffc44106f63ffaa47c8890b9a4a7caee882727f939b62a6893111ce1de43fa97cd2ade39b4a474fef925a24bcc6986b12c6624a28f7cecd3075634e488854d12665b4c49682352126634c8f792d11fde04847a58717101e4bac49a810b31520e5c1cc99011cc217d49de94a5110a1fbcbb587f112521ad4356857f28c256644a187bf1db21f1a7a5cfef212608d4497964912693fbec6991ef25a2244449996d30d3a17c444485cd253e3fbcab695111e523b747668f4b24f222a4c1d58d38a9a24cc11a869d212624c4473966b0ef21fd4ab7892f1cda523cc6995752c9224d28f7c307126624440cc843323de517c2144ea9af424f8ab1accbb066a32f282ad37921d1479e30691e6a5ef31246e0591589a25b3ac0ad5b71f355b4e23196d29d2f39bc7358600ada704dcb698931060e24cc49682350d3a424c2e685f1111224d41fb83911d2e38acc0a86b112520a541ac991506a20f8c1ee83df06ea0decab6894127ee4bdc82a56d3926624b4b69829511ce143411a869d212617342f8818d2c6a08547bc956d28ae64240dd81bd24323aa48d49905072224d2c82d9052ef65a64188831325715b4eb3593c7125d3ef6b7a8fbcabc75bd4b7553038b9a24c4c69850d11ce159c7c78ea92ade475c0c39430b1b743e4b3d53fda5ae4ff2c69c9312ef614344738ea8aef75dec49856478c1a5ffa875cb8321d54d3eb4696ceac93042c2009900b19f17347e2569b85424962c5bd4091ed15afeb5f8f5c9b83486c6e056bfad7e) (q (ReplayFast.packedGroup 6 0x55646e887df0e3a586c74a8e00a1ff24d4085954d28c24a3c6488f4b225e239c87f84011a2217c4ac888890d3617349928b2f1a56333ca7d96c125a220944138829239e38dc88e8fb52842355cc9d8ca7171e24b462094550f0242ac899974f12522af4a4d96cf1ec64ff472f8aa92e0e34148b5967d2e022d0c7ae8f653132511c97b93e3206632cca6592532ed24fe2b60d4fb1e96239caa685f12b2222242e68dd11cbe5b04aa6946111121a6c2e685f1264a43fc49a84011e964a3ca7d96a50332496447389350b9a5fbc885930aa4b324b41b092593206239c748834aad83586c3679084a9f724d4085946108863d2c87f85f12b2222242e6890d29f664ec18896c125a2209c4148e37125a5d3c494949b2d9e4ff477492ab23e606f40e08f8aad833d2c486993b0f0224d4a309903251e239c87f84010be2222434d85cd264a5a9498596c10d061a34496828d06c21a6c1a592151d0e3802b60d0ff28c2222434d85cd0be24c9449a84011e964a3cc9d8781261624b414683612d4a640c4738e91069538de414882725a2173434d8e372d9e5dbc4944e918d3648547488e00a617239c2e6930b2d8253fab52c8e7126a10042e6974f125a5a9498594ffa7864d1ac9dd461126a110c7a588e721fe173498a8361125a5fbc80f54fba51e3d2c47390ff11121a6c2e685f1264a53ec70091cf8be25644a3088271052473c49683612e9e0a34494834b0a421ac4b6792151cb5473e47388890d3617342f89325239d3d2ea30893108ce4a3eaa69461060e0d7449a90ff0be2564478c8889251e110c7a5993b033240ac92c8dd12ab253fc387871d125a61a41178f82b2775184abe90fe9e972444abe528faa9a5184183835d21fe10042f895911e322224947861f2afa3d2cc9d892906f20134bc6947d1ffe537c99e892d053a0a8c06780b7319e5eb47ad911f085610bca7e50ffaa9a24bc87f92d1253e244423788890d3617342f8932528c224d41cc89ab3152239cb4697ef1c0224b428594fb06c2640c0859227248e4aa420b92091dd2586c7c794731d2162a6a3090ff25a224c41ae830731525534a3090ff126a24bc968929f122211bc49895a5060e0e5c7b485f12b225bfcc8c58a9926222242e698a921095bfeb7f81a5052e59c449650ff925e5184233954d1ed224d4a308443203e0c4c18890feac8f452c3059646ae2f24b461f9716a2ab1e3c487934c9d2324a428585170c923a448aa516b8daa216c8b55903b2065cba904c80f24115a963e8850b2d825a943c098e2a9f73954a7d54a785c6529ac91c4410482648aae3c9291022571a7c9c10b1f255ea649a92a72b623b827c1c9291112173434d88112c3651842218401294261bca1b82071f063bac81597a925ad3e0e0ff813502623e0a88fc1ff0102447ac37d86f315a012c95551918a3e1efa8e5c08b2c51611e9bc9846a5af4b5c77191cb232215a48699154a1831acc781564f851a593ac6bc4cf0b2a635ac3fc92d06b261fa73dc9270a9a17c473d4e8d8bde3a328dbc60d236d53a6a7490c11e6e4e42736cc3f125a24bc62a91232f0d5c5e62497169f6f424c7db56f5a262530abfad23316965fd47bb96f51cd957269bc95d52b9164564139078aca34914b2895a29ec3315449797a11ec1530e6258c5f29854bd6bde9286a4db3d24b6252699b7636e47844f499c9a393cadd4e579caa395cadd52a19b6236cc7844f61af0a5ef497b572fae5e518649b862b28c15fd6bfa9626ab9357249c1572f831a5cba793c90d31dd4e4668e8d1f29d24fe442c9390a63f54ac6ab931eae5f5cbc7938f61125a24d4950869b0b9a22242f89457264a181472c8f4924d2131c93692f52936645485a86271f5a3a848c952f5937217c434d85cd124e2224c96932506c24bd4c8a9605212246bcbc783152ba6567c8eb52a986c23e64adb52a1a1264a8495489351ec224b449392cd125e0a34bc552a9924e3d844968f2725425cbc01b836121266454776978b25525052b97c9271ec224a4b97869b0b9a22242f89325242539be39c873f2e0d4a869508e6f1cd64a02950cf2711ce3d848498911254249a434d85cd0be2515c49a8e592daa15542218e2d216a56ac94f4e2d8d36244431485031e6a38b495f58b79f325e3a7f7c23532014a869508926a4275b542ff52698be249a4ac8528191124a02934ce5924d23d22793cf271cd6484c9508926adab3964b6a8f489e4f24c479383071fde24bc49a8f61125a62dcbc85227873256da98dc3f726353c9e8498931126a3fbc49787171222110c81595ab2cc94c6e1c8931a9fdf24c47b0892d1fde222449a8f271222489c7309559104a41ea913cf61126a3c9c49a8931060e64644889227296a4b8449354b58d3617342f89665296a61342ff871d2a8249ec7a45227888640aa793d0932b553d867b089349d2f5bd45cb52818d3617c49404f619ec21b5c47394b508864b448158f612216249c9708e969ec3110c498902b060e6464493835d296a3cfca26502ba5a2209481551cf9c6e42d428191cf0f9a3d829f1cc49249240ccb1293e3249a32cc79352f5921a2094a8351cf8a061dfc8e74e978dae239c443869b0be23a5cbed92f51f2e140c913507baf2224c293ccd1d1a3e4dd49e98e32b22b5a34c8a531b824a4c6ac81c1991266640c49698cf110e) (ReplayFast.packedGroup 6 0x49b69369016a67b4944649954f27fa326c99c97052542405a790cccf27f9553e6539251195e4f6c9fe54fb926a344486494fab0ff5524c3f4f4b9e96553c0908f20a577344c77f8d252c995c0649482373035553eaa792d12e0224dc7a5893525764cf449985cd11ba22248c18ec12ffa3cfc88f98650efa5b349e895fb24763eccb819165307e3b5c7858ee3031e08bc08597492f5a52cc84a8e691d4a3b441b09637283221f4aec8edb10be5fbc8f757ad9e9624cc95d911f2e0224dc3be822f11ba553c9689165111217349e893c12f59447eb80893712662374aa792d125763fdc88f9701126e24cc46e85cd2ffa2224aa792d11d8253f475895410dbe49c493794b31e964cf449695251262460c95d818f0c6218bcade8f0b212a54f47338e631cd2086c7558ed127ca58dc098887d225647bc90a83791dbe3b748a98e8710be39dc9e154fd92662224aa792d125763d2c9e08935021608bcb80893711ba17348c1933d08023fdc0c786252f5a1e54afd8dcd2d0a422cba4966104de3d5288fd701126e24cc46e85cd2ffa4aecaa792d10d9a447c38895bd1fed447eb808937126623742e697fd0d9a3d2c117954f25a2222495d93c11fee5eb6968818f0c6208241e99322a2a30ddc2309150a7c75e849f1533d9e9624cc4449701126e08bc49792bb2a9e4b44a7386310c5e42549e09200a5773d2c237822f3191553eb8089372a9e4aec10d93e4a57724ccb80893711ba4aec4128ff6a8fb3c2c86e52bb88de553c11792baaf1b20946e84f519ea248bca254e95a49e5c1490b8e949f0711ac2379584adeb17b47e94e95a4b6326c93197731d2948fe59796271ede3dd49b497112f42329c695923f2fd22d0cb7a57e9994e60d49bc90e51c665fa2a2bcc55194e515aa7fd4c32e2d5216477874f0e924e1ca4252c39ea248baa9fc7970f2a5966b0f93d8afd35e14bf450779e7e24cc2e688dd20ed553e49988892e0224dc412954f11c217348428f3f2cb224b41b0953f051a50648c195190efa04d44bd89350216100496194ff2d0a3c8cba495d8a9ff3d2c4bd846f319154fe4978f4b12f65c0449b8933111204dc09c882521ba11bcc64554f827204dcb8089372a9e242c499882529ce54fc6e8545798923d8462f9251247e397e90b8c9b24b65c1493192a11e923bfc80b9320aa9f24c4b808937026e04d409881392a9e5ce423789330b9a2374412888929ce42146e886310c5e3ac47718e5f0c8a515aaa7c92f1e9604c409a89311f0a5964496897b027204dcb8089371266209444490dd08de3db4149954ea32323bc8c857e9a49a5fa2b2cd701126e59644858139026e61b44994e2d995e5dcc78292571c593a5677f952b1d295d3e931974e9faf48bc77f5659911e04d40989701126e596438887050e1a56f449789330b9a2094a738fd708de5ce449856599e9604dc4bd81392e0224dc499965908de6322961c937031e4d5c961950a9f172d545ab94e3270605e47ae52abae3e3d4ca435723925e24a49ac9722a71360fc9c456afa01a5abaa10d6431a565082748d6c5251964eec9d9626b20734ac87a530b9f7a079cae454afb1aa52babf7d2751149496635786b712854f46499882727a15d76b6d90172eb95a96682936caed34d147734fb5994e3aa499c952b1ea6326c7da5253920e45be44f916ea0b74b4482d54cba64a436ab2ac9350216110c88e94ab2ca953e692294f92ca14f8ebe0974b29f3448ca7c4fb59a0a3ed27b2d53d26453ed66538d11195e4f6ca95964324be53b47da4f5d86560cbc4a0526da4da4a2ab80cf4b27ad53b668889351a46349468e8d1f26ea344c1e394ec9e973d2c49957e9a42e38da971c6b325c5386670c97e8a2d7329c91f56c1a49e5dcc92b96c0a9f7496ca7d4e01a4c63802ba7d64d1dfd42ae927977327f964ee9a598d49f6b50947da4f179ec64d2c78b531fa49a4ce490b931ea84350946918fb59f6a3dcaa43d25f290d4976931925c9d2b590c74a4fb5a1ea457271bd3392d814c86990922eaf2f341cbcb57bd98aa24bc92497bd28895fe665d8cbd263a0cd419697f8a39f1b9c9c3523fa4a232bc90b923f2d83496ca9594fba4c6590c700ceff1d2b348cb265091a6724ff690b952b1c5b496cb219487a4c6348c92ecf732c9b43d49175229a4523314b264f5f99863d7a8f4d1e924b94a3e8f48d16a92f525c92e5797a92e345a9edccb5199149466599250a47f32cc6645237a46e48fa931cd5524c548c66aa9230a45f355491754259aae498a8aecd57245d3c1e783915ca79f4f3c23787e1069961be200986eb143060cc505661b07e5982ca1d943126d622e722988aa03b407449651c9a39224b27ffc45d1ffd5136a268930b1ef63dca1258e1b1c224aac04c28d3011527e6d4949e9c9339249ed533f9c964cfa746c5491d194fd67b893f4a3c30f848f04e519ca25e5aa92cda52a49540638c9500a9eb11bca7a4ea99d523d827b8d6271ee159c610d9670b1af1ac42a098d6ae1332ec65e914b0fb241c278bcf172e115bd6b7a8c9a9e973d2c9709460a1ff40cc92755b1926a0e5cad855919e925c127a5d46108ce3d2c47389350be2564478c88890b9a518422190ff251e4b4441288271052521c0cc8e2d23e63e749fe833b21214a3eaa690ff12223d2c3bc928f11ce17c4444869b0b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c54bc1563bac765ae478e93faac0324ac496932b126e249c494900d2f46614ab6fcc5f2b215c0e6579702b05b41c4c165073af1e24d2c67d0d1262a473c49758539266614c36698cea793347468f937527925c12c3cd4c530f15ee6bdc9782a3bb3f246d34ec590523b1297fc5412661633e78593faabc33c44af0532b92664cac49698cf124e4bfcc6791dd12554bfe9fd846725fe08bc49551dd88ce570ac4ad2a731293a46bda8e90b19f24ac9958927125a24cc11798cf0242119caaa532b88ce4caa9edc5f70e2221dabc1d28d2f055d16ba293daad3b329c928532ba6565d4c4955469808e51a2936cf0524da5e7ac38d33f1dc54cae233932b125a24cc493893530e23f142e197912d3a24c2c38c92730e224cc4968897097e47744988fc120e624b48ee8927126624c4b6f87ff097e5804a99892f296659bc91e892aa0e724a429e90d11e16170ca5891fb1255477649a932b2f2161c649a932b1266249cc38869f23ba41cac38d32b187e2a9c9198b7b241248d4597962726d2490c499892d124e12fc5db9711288a61c44988c912a661ffcb0091dd2066315c6678ca7225e4934bea932b124e24ccc388931126a47741c88f9d06260c44a178fe6afab34acbea8929157a58aca0594d11892317cb588fb4a0e75e4449857d5924e08c4c0b5871926a4cacbc8591b925650dcc8d56b1965e2d0cc5651dd924e24b425f88971f821ffc8ee96b1124e24b43ff86d7112e12fc8ee98710a02170cbea53a3a74624aa995c467126624b449384bf26561a7c839932b1266406c499932b1cf65a8c4978f69305624d280dd01b124e24a42a08933125a3f142e1869f0be2458c9cd890d306620941838897097e41e4c158934a0f3403c83c98bf1d9a18fcc3e86ad2b323f8c8ec97c92fd63afc73f859929c1406e497901b1ed141ce49896df0ffe41cc8dd961ead472434412969b31514a0630b982ca65724cc496892726564a04499892d112e249c21983072d460c1c2199281126624b444b8927097e24d49c583972b32617c830892b045e63948fd98171dd652c49ce91c8ad4724bc4958935298a4e2c1cb98e530be47ec6d28eeb2d454cae49891bb1cd547262e19820a27324b4b6f91bb240e587ab41d0932d053af69058817104a24b444b84bf20c23af489c91c91fe61d0c39e982720be4d147f55281926624b4493928112525d5c995892b026a597449a5281926246ec735c92d12625b7c36b87ff11b6421cb0f5575a59a55d291ec311062650dc91e5213913a4ec29c4cfdd2712415abc5caa7157a3ee4ae75777a07a2e3c5bd8aa7124e2af4b1592232eee4b9a79bc9270a821a7cb5a52e796f65c1497392691cae3cdabf7c22f2fdd52e65978abf125252e4c5655e5abca24a28e7c8170f2a473a874d3d90f2e643a6eac3591f0a0d3aaf2d5e506f23752a68caa729a141563a59564a9a34cf4a688b7b154e2cbcb138b831c62415472a95c8a053571481495209e732cbc55389271e7243a282acb7b154e2cbcb138b83124e4cf482a8e30a3af638c3a09138ab3f04847f2515b8a82456ac16c59530595c662ca9718a2b71ac48ad582d899e60b29e1c37527854006ac2888f227a04e480051afa4662dec91a8b2f2c4e4da45c192d71ef65724a6893f4a32736c46d9988e9f5b042c11784432e913aae10b8eaaa397472c77257d782025f5a9c8c92f04e20a2c78a5465854211ac81b4f2188de242c790588d925e623477257b38f1e23bcbd955bfab7e24ba974c92f125201349749465301939ee493869f1cf54e56090828d00964e5279bd67d2e393a8eaae951ea67b2dec59793f526794bee493854125f63a8a99ed03d24555bd644796f5326947be2a085f71e223fe48f75591a2a6564499e50d396f65c14973926927065c72963cc3f125a315c4978cbb197a534c19887db258d62b6b8292e724d2395cb3e976c9f8324b43868fc0afaf5f5c8cb52d796f64b5ac78c21931e14b5eb759270ae5f11949d15919840262a289ec46f2741593e1bc964ea8e351c49cf913cadff44bc6889321999e44cc922924f242e496c9905209a46a48da990d2631dfe329c99052a9831a5e42913c2a131530de481b57719896486cba591532f625dc29e1c35306a139de0c09757285e5ae28a9d65126a749449fe954f26a64ce276ec37306954bee97d968e9dbf43bc9464eab843a4fc2bc3d787263d399e898971aaf5b2a9c4938929157a5eb2937caa731b23ee48578b2ead7708c40c08db71b7253744ba96ba9f732a9c7dc8926a58f4e0cb9592c6a7c35f04ba5913327c13e8e7d19842ad235a447735541ab825502938d03d1ef55f3e85597cf2d815506a6e8f08a4c344bca7792609d63439491254ffa9fe326aa7ec8e92761441e0c09106a3df140497854dba762536abf7c46b027e40627becf971ef94ffe683928f223e498c7b993ff245d59762198443060e5972734cff327655cceb9991309e573cacc875533925a1b5c44b9532af5b502c8774ed796f65224b78903d2c815c0ea9594ef24b957eea778d0524bb341c947911f29da4972b66d14b2c8e1724c845865ae3a5b12a25d52b1ea653bcb8f925f24c63414a25964da9da5932700d1e91c0152de1ac8dab06920c14a5b52f598aa24bc97a90eea23f344492f50e9a1d2488a853c375214d3d469188d211ea1) (ReplayFast.packedGroup 6 0x406e7e0932b2c76406c810516793d2459a810c92f08d624dc493892d0fee24cc25f9069204239ac4948f3f1cee54b6182952c9f83249c499892d265624dcb1d8fc127df5314381890b104a4fbc2a393d89f8324b4b1d8927265624dc49598ed20d224a2b1dd63b08d64cc44955281897e4a02b1dd63b1f8240f45db8b7b154e406c597962717062e3c5cb922b246648d49b49711187e312490d92091ed65114ba58ccf126624b444b8927265624dc6958825296254cc3828c9312564bdc11794c52d7211bc7c190dd25d6439c9e093d9126a344444f85ed0216620c8008797323e1d243a7892921a214748ab94fd0f7d4006b8b8c9b194e3414ba756b9ac763f0481e8bb716f62a9c80d8b2f2c4e2e0c5c78b97245648cc91a93692e2230fc624921b24123daca22974b124e24cca5895331262324c97b969d265624dc496892b045e12fc44b8705203a2d0c4128d2b199e344465397ad2d724004c2f98172e2e227c86f91632d5a326cb8497452fa95eb681e8b7b154e589c5c18b8f172e48ac919923526d25c44624921b24123daca22974b25ee5a7449989271252502cbbb8c9b2e8a32bca958f532bf632ec65e94d31e261f6c9c193412f5a5fc2a58c92b124e4cac49b963b1266406c73594b11a2224d422d846108de24bc7e08ccf165e2edc1178ca727924d6474853c9987e40f45bd8aa72c4e2e0c5c78b972456312462b8c5f125e34ac919923526d25c4490d92091ed65114ba58933124e24a455e962b2816488c97396412ca25a749e48937104a34ac897877d11b64ce46e6952b03ce07a4b7e9288a79334149e450e7900e3fc2944cf5325124982a58c92b124e4cac49b8933203639ac49794b12d735ae409890e6a96358ec7e0903d176e2dec553901b165e589c5c18b8f172e48ac919923526d25c4461f8c49243648247b594452e96249c9958937126639ac62b8c5f2c564b9cb28969d1252502c55e9223125e24d4200822f22a234446538d2b199e24b444b84bf2bde617c8fd9817026a04c4b568217043a52c47c285c3262a56641a9906130423f8c864850109fa324cb1e57f1af06521a735c825125a225c25f89311cd61ffc3be88db0dae5fc42e185ed268e46047944fc19f824ecc23593a2a7674cac49b8933125a4ecca628897104a1c148eb846f21ba17cc87451d79f824cac49b892d2c76406c9d9892b126620943829001113e2a9c4938b4326fe08dc25f8897203a34ac5db8c3f24662dec9048f6b246a2cbcb1393692e225114a998c93206624c4a628ccf17064164c0b813502623c74c538f852d5a437c8b185c323ae5c24736969d194e4ce4a958f532bf632bc64d971729a2615c55f8f3b21aa43443cb863b301d4ece495932b126a3f049ac892712664ecc748892ea793324cba78c9b18ae24bc61f892d1892397c62f93c89d235d5cbdcd437323d5d3e657969d2e8a485ca95964324be53b4ba751359262236c89a4fc19f8211ac998892aafdf04dc23597ef289d3f06b1d901b176e249c5978aa72c562af4a68923316f648d4b1393692e2230fc624921b24123daca22974b125224cc496932b126e34ac4128fc119264bdcbdc8927265624cc49b8825125224b47488705298a482c874846f1d795ee649797170e0a53149058c9b168643a42378d11124e24ccba2969d199e54ac7a98fc11926502c5538ca7195e57ec65d8cbd29a63c4c3ed938326825db4bdc94869d7b24a4905892d298a3fcc40b87051d7a24b449589292416391c2f698ad219e1e64a424ebda1a23b8c7f58ebd25e246442b1874b28b962b6494920b125a1c1444b84bf1c8e17b48eb90ce9d23329cb1d932b20362edc4938b2f154e58ac55e94d11252333c748846f1686315c5538927281630fc6248c5f315a34449198b7b246a589c9b4971112663f0464992f71a56486c9048f6b288a5d2c682913924f2397a748cca72c76406c5db8927165e2a9cb158abd29a230fc9198b7b246a589c9b49711265624cc7e08c9325ee312490d92091ed65114ba58929199e2d0c62b8c5f124e502c55398ad124e24cc9d9969d18ae34aca058b7b154e34147489217258e5c527e0c92d112e12fc49b87ff0efa236c36b8fc1220639a289cc92712665a7468889351a56502c49b8c3f125a2a9c6829139242e324c64d97452d8254ac68e8d1f29124dd4b2183c72eda497cbda96c524c64a34b268efe9d23249c499969d1a2224d4695940b126e30fc4968aa71a0a44e490b8c9319365d14855952b1a3a347ca4493752bf60f1cbb68e90a76724dc4988e6b0efa236c31c93b2a4bb5d14657925ca0375e8c4954e01ae8a32bca9594ef1ea6521eb8f948708de38028b5d12f1922326cbb98ca72a5632bc7a99260a31b01148c65733957e24a4c1b97329cbf324c62492f718be5a7472f916aadbf58946498c4925ee5b7a955ccaf2bf558f6add8fe72e0a58f464d96412e8a5b14a95978325555ac6b6297829fcf56ec719970519364ce4beaccaf2a563d4cafd56018d4a17347c74f3b925a1c1444393792baa4c9a9c7c543271e3ceab1dc933265624dcb1d8825125a11bc493892b29ce18c4bd19852a4bb54ac92e563b925a24cc493963b265624dc4129600ae335c644944e95af0a3a529fdcd1d2e1a0e9cba456e5976e5b94bd18b2eae2b34144998c9d2e8a32bca95925d29de)) (q (ReplayFast.packedGroup 6 0x34ac8138ca7199e324c5539233157a249c494940b1e2e3dd45a18fb93252449491b8bb72e224904c7d903318ae2e3cbfa8ea9201a344449b882519263414c29937d2e9d513e495822f273211ac09b952d289d5dd60c794e71265409e49390e1126a24cc4948543102224dc3c7900d11ba2094a739169204e5a1431788ed11d254f43f787f12ee9438649b88ef21c224cac24c92b045e0484c0c814b042550263cc9408ad5f324c5db8aa724662af4493892928163c5c7ba96af16f64da4b889239170624ac5a18fb91cf6511c819893712662094653881712625a2c1ac8d11126a482c4449849125611ac0c09330b09334ac86e8f1d0bda3fac9518b8f207a060411797a331a659041098c4b20da3704b4e9849125624a449b88252416222486e85ed1fd64a8c085822f1e3a205c38b85430fde21fc9de92eb0fe21fe444f988321165c2c7b2851d22ae165cafc924ab093333cc24851d0a7a480c3828c4131b6326c682974ea40724ac49a810b045e0604494920b126e209444490dd0bda3fac78e881710fe4ef4975889f31064f9c8458ff522ae63a42cb95f9240645a4b4286bb2eb23f7cc7392771dee3fc48058f0d124a174a805d0ad0ace172480598aeb09324ac08589371fd620946538c93212a3b8c9de94c50dce422c620984931b636ec6dc8c9b263a5c34700524b9fbe45a2b85c22f0302205c4988eef0dce39e4c24938906625584184834331c94a8e49b91cf321d4f960c0846b26614d3649a810b126e459c9a694ab2eb150263c79408ad5f24cc4938929125608bc90589372d5e403446e94e7111218bc7f590951b9a4f040d693e4aeeb24ac085822f0d4a539c2e68889031e4ef49e0821303aa4f9c7969035029641bc84985fd0ace455ac35d4ef32853c5e78b892aadc34ce49ff93fd29de347468f9489195e216cb70986aa39b12e48e65023924e347468f937527f2216c8114df392563cb46f981071dca5054bba583b924e24a4a058abd176e2d0c4958aa7291244c4bd18b2ea7c724bc62a93e29d9724ac5a196e4a04712e481155118be6544276dcedb1d9660eab73cc9b2dce650a971c81525c54ffea958f531a0a4ffa7a8d1e91ea15e966248c5f2e0a3ed44994e4ba9462444af08e4b294624442a695e11c8a5e929abc98727324d5ab0ad4551f9d488e553892712522af4a059222b1a72d0c49589271252502cbc54e7bb0ae4dcc99e568b83025a2a8b3c93722ce45b2716cca71c5958ee49b890b104a45b2995d8c323cd5a2eb45932b2c765184499568ba65658ec49689272d1639ec49b98d320d224bc49493351269650ea959942ad1724b4b45892f2c2a4cac49b8933104a58ec48692a2b2873d4c682928ead174cac49b963b2d1624ac496961512662094486888727b6249ca09991d32865c2c9ad924b009a08dc95d9901021624d2925d2bd12514aee2e18fc4ad174cac49b963b2c2a243449989272d1624ac49692bb06f2492c99a8934a57724acb1d8c3f154e48cc5bd9209246a2d0cc9d936924862e0c7ca944512664cac49b9615121a209495d8ff711b6324c81990bb124e5a2c5c78b97207a333c4968929157a3ee4a0595cf2e8e312497b921b287e5d4c850956b08c2116c78494432e0a326c4958121199e34ac49b89351a2256cc9f396a702de5fe4b8697cea49701344438825121a3f147b498bd2d3662cc7e4924b32324174ab1846108b663daa21c92d18be4a8c62b543f926e24344128ff711b6324c46b943f1a563f1425f869f1ed2403cc3e85f1107a507462b86b50d5a341468f8ecd18be510cbff8d111d294aee995963b1266585449b890d125a209444393db1ff21a2cc8a4e2da49a38b2b0ac92b2c764cacb0a8927126e24b4c69892f126a04dc95d991f12514aee8348936ac2b5854499511fa4a25b7c9fe912f267150fe46c8893287d4a3e683928f223e498c68892baad1724b449b89310ffe1df489a86d711b6421c443929d2a3618f43dd961f2d165322913cc93194e489cac857cf9a0a5f3a7bec9310efa236c7be5145925608ecbab914520d5489e68e8d1f26ea5c349e98ef31fcd585649a892b2c2a08dcac182192c7624acb0a9227125e4cac493892b07ee04dcad593e7212624dc49694c508d6225c25f87051d1a40747fc869f097e24dc486939b104a617ca368ff7283a227c46b906ea44f11ac9139930ac2b58542358ccf126a24ac09b963b25f224bc494932b126e24b449383f727ce052cc3c892f125608bc09b89291f6e58ec97c83f727ce052c493892d250254cc493963b1252205caa5932b126e24b4a6292d30a82225c34f84bf304a60cc48688250e0a51b4b2f8e8b304e4c1444f88d7289154ce5539233168664ec7dc8abd281664a440b85411eb22e3c5cb8ca72a66324c61f8f75246e44949218c55224649248198dc5202e49349958b7b207a3e54bc58e6d2e8e4ce4b8b8c9b195e3444a255879a01a61e2b0ac92b124e58ec23593c712620a8481b837306ee48541fd89290a821a7c49684bf126a24ac09b9753045e56ac9f3810b2c2a424c7ac902902fe17c4a0e5029843a40a2b1dc927126658ec871892d0fee225c99589370f1e3f04497901b2e62242c387882520d24d6c49593c127b224a47fd8237009a41642a38379068a1fbcc0d94711e65406e80d8934a1c724b444b86cd21c5) (ReplayFast.packedGroup 6 0x24cc46d8aa724662dec90492350efa44bc5db8935124e48ec94e88252a360604b468b8f222a5a1447688e9207a08bc08597a32e22420cba498e7165e4904bde8f09299e2224b138b83172e48ac9f197a11cca060423593309ccb34ac86e947d1e3a17b4732850104262d0cb9e906d31b2333caf48c411892317c9739651249e489482c8ca708c24ce4a958f5324c232bc64e96c52e3a538ca728efb205148968978aa7124e24a455e922328165cdcb2095c92d8a3274bb9922530d56196b45828d2d5e24dc49988db0efa24d491d882503025a14c3283792b8208c4bb294951256647cc478139222d6196c328d2b176e5b24553923316f648d4b578933126e1df491d91152e2240f45c78abd124e24a4a058f1717062e5c9158fb3165e488cb208c4b2436482492094472e9658ac46d8935104a5a140c0892b168608bc085974931ce5cdcae495a925ce594468289370efa24cc46d893524762094b42822f0302042cba48929124e639cb9b934121065a2c146912f1a225bfc83494c1311e5c6c1a08c9d1c5961960c0846b266224aa7d9d7a312555b26b648932ae7b1fd440787172e7a1fbab64d6af2d9224dc3be929d0c62249c49b877d0b9a3ecc44493cb2a231a94a8856c9af4624aaa4ac92b02165252a6ed4dd2d915abeb578932af735ee449556afad5e24c449a892b30ca324c5db8aa72466539c5bd92352b722cbcb1393692e2248e481e8b8329762e3c5cb922b288e40cc49a96af030224ac653892716864dfc8708889126e2094695893121ba3c74c2e985f323e087410b846118aa3d84b4e93ef199e62ac3828c411892317c9738c9b2e8a32bcca1978329de32eca6996351f1653dac55d68b2d5e4384a738aa7124e06044958b4326fe52ec5db903d16f656e4597962717062e3c5cb922b126e209444490dd1e3a6174c2f8461246648d49b49711192624d4c8f8f612472511c819969d27de333cc558935323e315410b821d030224ac653810b046234ac6498931176e24dcc1f94f329ba06a40d58f5526b60fc487e902918826244624933918be434cb7358abb15631541188fe1194e042c6958d1110fe4ef4975889f28d65aecb868e5f126e209444490dd0bda17cc7f5916911b2235c4939075154e48cc91a8b2f2c4e4da4b889239288e40cc688968b298a3c2c7328e7d1f422afc682923e9cbf31046828e5eb0cb24bc9ac8e90a9ef53dcc3253efad165abc87094e72b722a9c493818112562d0c9bf94bb176e40f45bd8b2f2c4e2e0c5c78b97245648cc91a93692e22324c49a8937104a222486e8f1d323e3d8491c9447206624c4b4e98ab18aa17b42f98feb30be6174653810b046234ac1ac8d1106864fbc38b880f188221fc9de92eb1892227cc41946b27ce317cb5d970d25ce326cba28caf1d0660fca7997590352564a741d16911ae236483a8e830a8e3a043f787bf0fe21ceca72906f18da5c74b62926d25163d4ca4392291ebe2afc80b95f923993a0e4078825111243742f685f31fd63a0ca3e86430dce5c2cc63926b1d123d3ac55c935126e209444490dd1e3a647c62a818130be1184c2e8217043a17b42f98feb1256329c085823116f634ac6498931176e459c7fb98ab256e63ac47688e929e62364046954103525ac44959083021624c41ac83430e2e42049de946aad63333c7aa935b07e243f48148c411df6624462494e52672317c869971d3286326cb584f55830208c44959083126a329c085893106b251ac7aa931d04be4ce48e1952b1a0a0cac7a994faa977539c55389272d5e24ac5a18bb724662dec91a95b9165e589c9b49711247243844448937104a34ac64989352d1623bca5d892f2f7a437481985f30bda3facaa8990f22ce235c46c94c50e2a4a4432c865d18824bac41d8f031a0a347c83a92a3126e23bcc6352a3999e3154b12892f1a225a2c55392a32fd2515c55f96e4ab735e8c49554bb925608dc444893711de20944988359051a0de4200804d301252ecaa891672176063c31c863b2b720a341bc94bb125622244129095290a21faadcd10f2b724d647e894551baa116c23096192f3e0d3c18494371be6084c79697011d560eb41d78fc320ad375682c98a92a7a4f02bcfc92b046e54f4c9593c131c24ba2a3ec88928f9539e87096af126224dcb45888929ce08c43178631031e2374412893512565e7c4958231051a0de4c8f939902624f04a9e8dd4af3f24bc84a90dd264661743ca81ad1b994386b5798ed125554b612e952cad5f324cb4596af125e44cc62b8aa7157a249c494940b1e2e48cc7ba8bb721c22dec91c924920664da4b888b83126634444958b431f7239ec754969d2f463414597979f199e485c65397751256060423581372bdd5dd66959775243a60dcc1a9489263a38dabcfc92b21c25e8c597968b126a5abc4978d05021640f4649913318ae2a9c55e89271252502c78b92331eea2edc5bd9239249240cc9b4971117062d0c7dc8e7b1d525a74499893720d23104b6e8c9b2e8a495cbcf93e512555e7e6958ca7195e5e7c4948811126e1e3c444822f104a23bc8b386592aba4e4c9e098832b095e7e5c798d32c825c6c945979f251e3d7c9148cbb197a57549bc9066aeeb329c6678c93176e3444ba78c9b27ba40f4b2050e1926624d449896af125e4384bba893720ee24ac2009849289e))) (q (q (ReplayFast.packedGroup 6 0x5b24237890b1262329c6498bb720aa2a9c9198abd124e24a4a058f172fee5c448ef8ccf120a23f45c78d11126a58e4a2e98491a562cbc682942911ba22dc5bd94d121f150a6b45893520aa5b2449b890b1262612459796391a5651745a18fb9125610046538c93176e2a9c9198abd124e24a4a058f172fee5c448ef8ccf120a23f45c7846f1a223414a14937116f6534445f90f8a6e324d482a893728ba4dc4b4596c9121624c4c248b2f2c7234ac494881716863ee4495810b045e10046538c93176e2a9c9198abd124e502c78b97f72e22477c66789eb171e11bc688942916f65344bd68181207a42fcb7c9223288e310481a96412066312c90d8dc12d3a645c75d961cb22f645c7278e4d2baa56a47f35917926e53146828b2f1a562224b64890b194e249c494940b157a333c4f59055171e11bc5db8d11154e645cc0793f930225642c8bc929102e482cc8b8f0b1d4e4f52b70cc5731f65b845979647126e24d482a892912625b845978b8f124e502c5538abd1e2e2d0c7dc9929172e329c5db90772d7e513c69589371252249c8068b2f19262edc5539233157a502c78b91df2fee5c44c7d903318ae5b244858ccf13d62e3c2378d111a0a614c9ee8c4125065224b6f5647a9a23aa468296471a5654b4bf756e1af4624aa87cd03d2446511cb2090331896486c6e0969d21f25b844948817194e452c99c93fd1a3e4fe4a7490430a2e1d2c8ab56e19de25754ad49226a1f34dd49bc9591ab525642a14cd05165e2e3c493892928162a9c55e8f1716863ee4c948b97126a24ac085822f194e324c5db92332fee5c448ef96c9126e242c66789eb08de3444b5f900d288e40ccc29984d1882312497b921b2d3a50a477895d5244e4a0c87c5429965e2d0cb6489371216333c48288fd08de2edc688892728525b8480b96cd1e3a422ac24c92b021608bc2008359051a6124c0c990126ae053c0a682d32939517649b96c912625a2c4858359051a11bc3cc8348a7ab609c3a893d4ac7324d4495822f27325a2c237952d2c71415649989351256100449b905511b623bc3be950b0c7618e4b6489eb2d165174146846f1112579482a94b71256249c49b88db11de1df4a858639031e546486886cf275a1f3c3e587d12d92505c10c906d111227ac48288fd08de52a425c907130be1802af2c9292bca59bc1bc98ed009a5514a5e8e1122ea521471c5519926e41543be88db296e24d4477950b28ba5b24237951930115c065bd892b154e48cc5a1993b17062af47dc8e7ab01324ac200818f2d160a3449389292bca59bc1bc823730125514c78991b2d1e5c047089817253643cc77a9688aa33341449b90550efa249c46d94b719222edc55392332a322dec91a892b168664ec9b4971124722e0c477950b0c7618e4a2e8ccf225e5a2c89996c908de3444b598c5731f6329c819924d242e610c438961f1a563104b129785267254ac79095fb291232bc64d96dd24de615ac21d055225e52dc648951916f62a9c9199235176e24ac5a1993b24724da4b888927126e236c477877d2a1618e431d96b331f640cc6828ca7249a315c29089350802063cb6489eb120a23f4b45828d226611bc688984318825894bc293391ca60de4c7682372d1e34acc0b90a3319e3c82729cd1128ba333c6539055225e52dc648968b22662edc55392332a322dec91a892b168664ec9b49711124e24dc46d88ef0efa542c31c863b2d66315c62096252f0a4ce4a959643247263ec819924d242e502c5c1893508020a34b64846f157a3ee47298e7b2dba326c65794ef2bf653b46838d2b1a2621cc7a893f923ce4fac98458cfad6a4fe2b59d68d2d6552de444892b126e415446d88ef0efa542c31d8639031e5b244f5968b28ba0a34237892706b262a44948521296e14fcc6790d11b5640dca0b93cb060a1b3ca1b921520da1724a3b960b26de545c9c994030f461e9481854b7a96e2cbc82a912f2d1651746539133176e2a9c919951916f648d44958b4332764da4b889239170624dcb64846f051a62a455e8fb9124e24a4a058e7b288e23f4482905f18ae5e84be0924d11b623bc3be950b0c7618e46678d111a0a485c76788712c3e34ac7334ecfa8ba333c82a912f2d16329c8998bb7154e48cca8c8b7b246a24ac5a1993b26d25c4491c8b83126e5b24237828d31522af47dc89271252502c73d944711fa241482f8c572f425f049268d05242e52dc5978521126a10044f588ef1a223b3c695968b126a54b48f34ecfb086399eb6e92451ccd610e44488db0efa5a2c49396e930863b3c1758eb69ca724a47298e5528225cdc9b790030c965a0a8f3d7ef12553ade75b92f3221a1a8cc6f54b7a0aa5a2ca2e89372d9211bc14688db11de1df4a85818f296d417e494893711b623bc3be950b0c725a34868905ea8bb24dc48596c89ccf3104b6e8c572466589c7ba93692e22341488f97152912399ab23cc9320665a749ee976d16ae5224aea9647212145ce49b862522e54156b4589312d9224dc4858359051a11bc49583491b560c14a1b822f2031417e44489290a4224dc4778817239e521482f905524165c6475c874b0e7a1abc734945d31d2609cc6191e72bf14f76649903318ae3aa4928921727ba5dc464d8d1d1a3e4dd4657920d24b94156494905520bd5b26b6498651256315449796af126e) (ReplayFast.packedGroup 6 0x59dcbc98e69157e12cc8088b432b763e8cc6c8c4129a2589462493e318be4934a5c9651267254ac7a995fb195e326c64e8c912d8a5dfc7c29733282a5b8c682970d1e413ce65c7903d172e48ac9f1924d21b632447b093392a563d4cafd8caf1936530c5a1903d2c82249c3be88db2ade2e3c5978aa731b23ce4b8e8abf16aa2d5c9ef95d526f21864b4495cb0ff63f7a86dd77f2eae5052af3c92b126e5b2423790552d1644f409a8131121624c4bbf9757282963b6c76892aa6ef18943329376a15f249c8578933125624dcb6489eb2bce5a2c498905508de436c14993852eae639286dc93106b224dc485846f1b560d241829437227942be82a96c908de42ba82ac933176e2a9c55e89271252502c78b923320aa436cbfb971121de315449b892f2f3a3104b1296c912565e8c59789eb2bce4cf4624977718be568c8ef97bd27c62dec682890b199e2e3c897903d030211bc5a193311a565a7464e984725e95a76b4e9217124e24a4a058abd21de315449796c908de2edc688968b154e5d14aa7952b1a3a347ca4493752bf64f4c7585055926624ac6498bb7154e48cc55e89271252502c78b905523be43bcbfb97112f7a40cc81e8b8f126e5e8c5978f71172e48ac7b0969d2c565b244858ccf18aa11bc688968b1a0a61345bd95cf2c82530c64d974527fe5b240c0846f26614ffe695954f27fe5224bc18b4325e961366498bb7154e48cc55e89271252502c78b905523be43bcbfb97112f7a40cc81e8b8f126e24bcbd18b2f1ee22e5c9158f612d3a5b244858ccf1a0a485c62a97a1111227ac0c0846f1a2224d480686a50b9a2374c268fdb30a631046248c5f25fe34ac6539227223e36cc95093751c665c14b8152ff845e24a440b8873026e3edc97f93251d4e609a82acd05126e5b2423790ef1216249c82a8c93154e48cc55e892928163c5c7ba8b431f7264a48929237176e5c4492097bd206624acbd191732e023d84b4e8b7b165e333c62a968b242e329c9a98d1d1a3e52249ba93d32eda38ccc545353ad3a2edc5539233157a249c494940b1e2e3dd4877892f16863ee4c9491252e2224dc49597a3165e5b244858ccf120a23f462a846f1a223c849a9911f267248746209837097e32ec65e90170fb21f54c164e9b9d36412282ac92b03024cc469551738a4243bc49789272416205c49b900d22e5436e49390ef125e24a4b3bc93711b61df4905968d1cd145ce49b968b126241dc49386a50c4a43bc49783592d9227ac47785cd11ba45cc44487990f2a3fac9db9561268a419cb3b90dab153530cb81d33919365c0a9a9d6c9126e242c66790ef08de2edc688935318aa5a2ca61903d2c8143be8778932ad7736c4b5d50efa1de62a482a50efad9211bc8579054a50f2a9c493928721de58e462b4edd851a0d5476e5055924e24dc49a96c908de4154485974b125252549ab8b2f2d1657cc648892b225e2edc5539233157a502c78b97f72e22477c66789eb171e3414af38b7b2e02060481e9223288e4cc4b2090331a56312c6e097b1194e493c99c8c9b242e54ac9555357af4624aaaf9c28d06b236acaf9830526ad5256ba5968b2d9224dc485828d08de24d449883591b5657cc182935792564d5cc72574bae9662a4b64846f215e5d2ac54cbb720aa2a9c9198b2f2c4e5fdcb8891df126e5b24237890b2d160a34c548927208e4e5cb3787991262236cbb0956f302234148978c9106be08c4b4f8ccf13d6344449a892b1686525420095e731b234ac8a88ca716f63ef40c0971d288e083c6259033042e370492690c92121636e2009204af635a2c49397b131b658e6bce8c40ae975d2c6489639165e2d0c49596e1225e2edc82a8aa724662af4493892928163c5cbfb971123be5b2449b890b199e27ac48288fd171e11bc6888d052bce2dec99e903d31a6511cb20903318963704927921726c25b2449b890b199e3414b70912f2e9632445db9055154e48cc55e89271252502c78b97f72e22477cb1c89eb1256579c99e9447206640f45c78b7b31a659046258dc1249e485c3be88db2ade22245978935080211bc6888dc52802329cb5a98df26725b6c620952b24b65ddcb218c9b1a4632bc918975d25863dca9b0cd2b26c23104bbb8c9b2ee642aca9594891dbe57ea9b0c77d124e236cab788890ffe1b5c8dd84bf26c244d47be98df210e587cbdd87cf0d463cbaaf3c889045e24dc46d850d2a221a942e6818127a2579cade8f8f28655d2eb1c8b2f16865b848978bb720aa2a9c9198abd124e24a4a058f172fee5c448ef96c9126e242c66789eb171e11bc6888935194e5d2cb45846f12160a346d58889125608bc4f5892710e65004a96906b2d6a4d5c9658fc9213e54e4a6b8ea526d55d2e695974b1112236c493900d0b9a4b12ba5cb7b267a40f4c6994472c823414625921b2e96493490b97712f3a3104bbb94f922a65c54a4490eeaf3b236c3be87ff0dae4d84bce8fa2aee32edc82a8aa724662af4493892928163c5cbfb97111896486c68291df288e2e3cb4591332d9211bc6888c572f625dc4922971529124a1a7d1c7051f454b1649386a527a2535c962985aac735e8c49556e1a0aa5b2449b890b126a24ac5a18fb92d1611bc4988ca719262edc5539233157a249c494940b1e2e5fdcb8891df199e241447e8d112dc22d0c7dc968b126e)) (q (ReplayFast.packedGroup 6 0x51845bd9209246a24ccb648937124e459c4988c9111b61df4897956f2a6e2e3c88a903d12562d0c976993b17062e5c7ca92412d0a24a4c699747288e40cc94e85f1111218f431f98132d025acc25f8ccf125e315cb6e93c71d5234ac927916aad0b5b2449a89371266459c49888db0efa54dc495810b2d1608ec41285f111125a146e695432df2376c0f290dd3039550e49a892b07ee550c11d810b126e45948b496851b9a063ca6c9535295651ac83f52ed926a5b24499893722ce24c43be92ed266a24bc495823b0216236cb458927104a4a74a8d968d2d0a063c31f863d1e223fe4a2090953216640484980412b4e557c7099759256252acaa495fd1cba26648d252eda2ce5b24499893712621df4976892b124e24d408588db2d16209494e951b2d0a063c47688e923de24ac4978401051a042cc0c822f2ea605b40b7816903ba5d248a8845b2b8a0dcc9f651ef8c7a18fc0c788251252150446d968d102e47bc84a96d91ff23964aa594270b3215942b3942b1e02484c4405167926a24ac8b38e91126657ac49b8f692d913a4649793591d21459eaf589332d9224dc8b38f69125d47beb4691eea2cf57acb648933030224ac49a810b126e08bcc5e84012d160a34412835922ce01ec184992f211641541038dab0f1e1c7c38e8ff922da4a748aa95932eb14156a308933124e5b24494905522ce64bcaf5968b051a24ac49a8401126e62f42f8822f0216422cb868f6916f62a9c9198b4332762e0c5c78b97207a634cba394a71dd647e4b6e923526d248247ca92412266315c92497a127c22224807869f1a5634448899883305258a480b8d052641422e77588890be224acb4589271b6636d41748045211656046e49195040e58b4b5b8daaa2cf24dcb648933125657ac1178935273206040858f69317a1004412968b06b2459cb9a8131286e081c7c28eef04e2527c12e93150f1e1c7c7fc90b122da4a748aa91bd1bd250cab9ad68b126a518449989372d9257ac7b489271252415449585f1045e042c8b394a7154e48cc5bd9235168664ec9b4920917063e54920913318ae49245c78b97207a634cba397a127c2060444498bd201e1a7c20088251a56344488998833052405cb6d8d052c524c84b6e991525765cd4392953f1ff25fac8a0987d0afa3bdab14c92912561e3c4089629304d47e6c8a92bb317d459e495840105d201148459391286d529ea30892b2d16060449a810b045e10041468359320201144958401303208640a68145029e529cb1f55ebabd624d48b3892b07ee24bcb45829506b224ccb648937124e11ac8fc8137046e502497696bb021650f4aa197571b8a0604ad592d92a6a424c10b93a707ba40a49e190a7060a3e14b358717269a4ae4a2c8e8d2c1206e40db8ee50dce39e47ae91c2a8d704dca3555eba2ce24ac49396c9126624a4af59055126a24bc40b83f72d1624dc6e28137045e4f9ca048fb72c52609e34f89290a8217c44449829304e17243078f28b05312e4c145629830208bc0858ef6abd724ac092846b2bd53bde77b96292eb240d475c5167a8c22dec4958aa724662d0cc9d8b83246a4da449b96c91a0a459c31b8f95241249045c78b97207a5a2c49a952d228a634cba394472f364f1c6499033124e1a7c494863d0c7e063c14a8359126620942f88889045e6094a0d908303ca5a1485d92cb1f9261d497e8dfb314e17fc1ea83d124324794c5c52cb92564b2c0e3807b20d5506e49396c928c224cc4958d0522ce063c49b86370c7e18f45bd8aa724662d0cc9d8b83246a4da47ca903d2d1624d4a969145171e634c4948b972e8e5e6c9049241288e4f1c6499033052a0fd4085869f0be208bca0d9825104a626c099813b327a42ecab0589b924e5b24a308933125634148b3818f126e18dc31f863d16f62a9c9198b4332762e0c91a93691f2a40f4b4589352a5a45145c798d312522e5cba3979b24124904a2393c7192640cc14a83f502161a7c2f8822f28366094444882506b2626c0259561217622e4c9e8395259662847e4909f243239cc25f84b3312661a47fc96291dca37746eb8ef323863b9c79f8ec6b27b24ac085952d06b241ac7c2807b327a472aab0c93502160fd41ac893722d25a14bac826f04be52ac8d083951c4e5582c12c9370be208bc9e38c93126a042c688878f304a3fac667920b18ae3aa4653974f19365b74b0f92daa83724acb45892721160ba4022941b07a2465ca4c817d22c55e6e49589372d92459c31b968b126a24cc0c7822f2f3555867c29560af370a54495812507c62094bcd943b23c2042c8ff952d06b262c47f4906b02de05ac03d830923963d746dc82e304de097ca2d95a12346619cab05167ad9224ac09b93c7126a0fd4b458359126624dc4128ff7045e11ac6e2818125b242ec085940922ce60fcbac943304de097c0d490eea0ab24dc976991d0f2a40ba877d1a11c4e470aa30c93328c25b2649b968b154e48cc5db96c908de43bc4978c5520aa42bc5bd8933125648d4c768d2b11fa242c89e8ccf31ea04c409a8ca7165e589c91c936917065c44bde95e7225e3ce482a90ef215e24ac11b89372d9211bc493892f31da63d449995e711b61df40c098172d1a44bc5bd8aa7246648d45db8b2f2c4e48e49b497112f7a2224b458ca7227a04d409881391216333c6958c551a22) (q (ReplayFast.packedGroup 6 0xdec1ba950931ba3814a52538fa3ba443cb64968b2c664e3a833d06729254e3ebdc938f2d165b248ee910f2f020a5c497893312564e84c1c8f68a7434e8409890daa71f24bc38b97b912164774b648927126624ac412818d0f1e203c44493c1271e41643f7917b0c6e4ad4c5290c10fe24064c6051dd88ce5b2280cc8d711d223529acd4152f015ee6bdc910f2d9224d40c69790af73119cb64510f924e443cbdc893126b24ddc470877d0d4a143480c91dd125e5a2c1bc828d2d1e3e2425c8fe323b616aca6f892aa947528c49887790fea1a9428688e72a222224b43956f216a5d84b618ee3276e5da29acd6c920324774b459359126a648c4955359ad164774497828d06f24d64493910f12624064bdc96c92d1e646c49985f11262143447397cd303e12e47c4591b8ef258bab43c93111ce5a1a9acc92b2d265b22887d01923ba24bcbdc89312d925a2c499910f26b25204485837922220c44189991aadb75894bc28ca71a225b6c682931ea6b35a2c8ee892f051a0de488790192d9224d4495804d26b23f44c9189112cdd648e0c6892f051a0de4c91804d23f648f47e8978f085a3aaa887c927126a5b2449891dd203224acb498237031a24bc0268401324624ccbdc968b221e0de41469359302e4174b4782e705ca59bc879972f0412083c91e8135026204e410e82171d564fdc2168f5b2232209446d90fb20b559be146892b046e0134b37904706260ad4a1b989d1f7543ce2f8892b046e24bc0268401126624c4b4589270ef2153487998ff25d23bd408098e12fae5a248cb81ff213e3782c7fc5f12d2a63fc35886332af1406623396c8a3bb24cc8ee892ab1e324c43fa8e510ef25a46b488930a3bb2224b6491dd031a5ee44988935124e08dcc788467302e406409c81352cd648f484b877d11b6231cab790110b9a4ddca655011a3ba5b240c68927126263c45978aa72f7208dc233901902724044b45923d222224d46888c91176e329c897972f1a56589c9198f7523f604d4667837906f6085c10e83752192425c3be8b4331b2236cab79793302231545bd8b8326d248e4b8897bd206649347188f61267254ac7a9925b2d1a44bcb458aa7124e3414bce96431882348c6248f0f18be34846898d0729de32bc64d9705297256ec905920730e1425e0c69096a02359ac8ee8237124e5b24233901902720634c0b98f1120e240448589310ef2249c3fa88892d92063449a923d0fda5e3c87990bb2d12172475390113212460c259860b0c1a20a4809566ba3ba08dcb648467203204d409c818d2e5e222449a90dd247a209484b51dd926624acb6489312d1a249cbdc96952d264774b64892712625ee42f896952d1a59ac348869f1112243423496c92d26063449a968b212e3e747748047026a0a5c8d492d11dc6486474d51dd911217c4493869f2d9224d4b458311062650dcc458ee31dda170c7cc94150bfe011c90c91a8b1173ba4c4591dd1f3159aebdc89312cd65204499566b9266249c498966b2d9224d4b45818d08ce44fc14a8e0d2d3e560c495513fad92249c49897b908ce0634b4a85f10d3e24d494f95dd125644fc96890952d263ba4a80988b1d1a5c1c7e485c9107220dc73787470e9a369c7cb91e31f323b9c7178fbeab070a541c88467031a08dc1fb93a72b063ffcca253af9262239c3c193aea12f5e3c7ce92a70886425c04781b3242152063be882511b62434a4055cb9f2e572cc8397aaa5c7242497157b9ad92119cbdc4e4da682393488257b9ad925ee40cc8231126a110c7f6820f12563e4ca188131026a06ac9539118af735b24233968b2d925ee4497892b126a3e4c97689330886061ca75810b047650c449389312cd6333cb4681eb2df240d465395c11e122e3c553923316f648d481e98c5241231548978c911a224c6c597962717062e5c7ca92412f7a40cc926971325a20e44953929f1a0a34ac7b48ee920a658849158ea91f6a530c98f8ed726ea4d0489497bea0a717c411d8935021624c48978c911a2259b482992bb32123104b129785263e34749fd83a526a15c4e495893525da329c4988c912f722e3c553923316f648d481e98c524125a2cb648443125e3e4c49989272cd6061ca75810b2e2608eca18931b165e589c5c18f9524825ef481988890be21a7c667968d03d207acb7c90352b823c2462a8d112aa6442cab791f7126a3da4a1e968b052a5a7c85293a6a3ef3e748fb83111a0a06c4b9689352d923e4cb6489351dd2369c770572dae5a5104188893507ee580c95c96732ca95106695944110523a649929909230617fc75294d51f2e627cbd75441924e1a7c498912f1922510477190f30a0257a48e98c412f0d5cb62f8869f12625cb4ab78889126220a4829904923061424a6a5049911224c4414905320924c94c8485ff1d423e5cc4f8f66af7f5cdcbdf566d9f1a5cb28e9d56f1262347c9ba91051f2e3d9c8e98567107e17fab96d4412e594c6e98d966d2aea3da4b8752edad92066449a96c9125608eca1889271262143434e97b9125e24cc473968d25da249cb648935125608eca1889332ede24c4473850d0d3a18ac2e68f8eaedf042c7c9968b2cda4a9cbb752edaa221734b0d8f8eaf735b2449a892b1f2656c4bdc54619262554c8859688ad9324dcb64890d28c1459e49b88d711d245a2a30caa72466) (ReplayFast.packedGroup 6 0x3b8cae88eb32d1e4854abd95ed23ea413c2cb8ee711e6196c326910d0b923a9c8db568f92625304897924d124e443c49492cd126a56acb45828d2d9206346538c912d2a1ac4c3e86332d66315c8998aa72466502c55e8f171eea2cbc7b892370be21a7c495854125f6594c9c6988b1dc66454620924324925d8c79b8ccf16863ee4688968f2326592c8d796252f0a4ce4a958f532bae53bc65796ed26f660149bc9460a71b24d4b64818d1f394b36a60892b0242443c4948521249a5b247f2924d2b56443c49496c9126a5a2c4938541272963e649485212aca1d2cc7c539592564e549668f99031a5e3c216938d0242100435891111dba555490a837704564c5c8ac958b27e20f9c8cc91a7255e0eac8f854c19266249c498910f12521de4a608c572d1656ac8998aa72466502c55e8f171eea61845978f71246e150cb688c41248649248978c9131fe2edcb8896252f0a43fc3fa90a312564934b648d1129465c040c6937b23f65bb483697732046329c6578f051ea6496ca128f7322ba49446829642b0c324ac499968b2b56249c8879395249a5b2449a893102421de4966818d1f325e3c85d956f1fca1de449488110fea150cc3096952fda5814856524d88ce5b22a78c6b129e1575eb8f925f284a3bfcb52d15d2d4a640aad5d10f12524f8c49596c9031a118c09b932d126a4f8c493910f125e559484995aaa36724a440b91b31262249c2a18e510e2e1fd43bc9719297e5a44439886b0b923a9caeb55a9a4b64ce4a12952b1ee6590c928915cae535ca48988c4b2b51548e1b482232a4545461fe823322a15c9e495987b2e4d640e6929902a4a3348cc81521b9896486a89dcd2b227550966959424a4c734ac931522d9a5648b2b3ad67524a140ce8199250af835f049264f719ee24492c18d831124d4e2682793889e573cac49b565d830e5972c37d86f125556de1b095b6b25364a473d5895b12a24dac4ccf1731315e2ebc5892aa0b70e4482d4fff87fe3ffac75c46f31d5613e237984eb2533c5cc9453e3a7c624ac4978933240e3da44995207924e443cbc992072b3e494c49491cf24165b242198307031a119c290881711de5a2caf891fb1ef241b4149992b118a1f1499f8eeb26b94cfe4448f0b1dc64cfc77685c3282a4c9403d9066b2572094c2f8dd0a4a724a48e7920b1fe6205c47788250a86242c38b878f24a65eccc95947f2b0a51f497587ef20323b2446c95f90e8e49649df559fad92119c0908fe4a40f249c88789290a42205c47788252d921df4903968d2b3e482cb59888928fa3c2c7f993450b8623f448295171e515e4e493910f1252148440b88ef104a5b24498877d240e5a34acf920b2d662224a3e8f0b1fe64d142e188fd120a3ca4a8bd5172f2664cc983559f88ce567a9f1d3e32d924d2c493910f12524dcc2338ccf154e48cc55e940b1e2e3dd45a18f77325244946958c55125e48dc49a968b031a431cbc88bb71d9624c46489711306e60d4aea9379225e5ef497790e5206624cc62096daadd73c5c5a18f7732525bac49553e3926624d4b64934b26e6249c8878929218e2a9c9198abd28163c5c7ba8b431eee64a48928bb72e2248dcbde93e308ce0634bc88931225e32447b0924f0a1a333c6958c55125e4d0cb4688e718825e947a48e572632482c35285cd2d861922863c467031a5e444998929125e150486384d10a421ac4c4292e31262526c30f98d70d3a143440b968d11ce5f34b6795e1224e3e5c2e289030dca1b54ab7864921860c54ae6933b272e53d48e35373ad924dcc49a8fb508ce5b227dac18d2f214dce887937312664d2c6678aa724662af4493892928163c5c7ba8b431eee64a4892892b18aa24bcb648d1112623244b46846720663ed4b808bb724163cdc8ad969525ae3b8cb0295bb1f463104b12978523b93ed649396c9221e24a4497934b126224cc2338c91199e2a9c9198abd28163c5c7ba8b431eee64a4892892b1a223ed45db98d722b64b5c7b091dc9f6b5b24493910f125224bc9a589311266119c8978c91199e2a9c9198abd28163c5c7ba8b431eee64a48928d2b18aa3444b4597111ec2493c6538fb529864774c1d8d05263d4dce5bd8aa724662af4493892928163c5c7ba8b431eee64a4892892b125e48dc9b997bd176e635c8ad92d6b07724cc5bd910f30754776653912f125234acc6b915b27f2341498f57bda4825ef29b9d71124725ef296bd2d7306e4dccb2591aea69724ccb64818d26964774bc88934a697119cb64547da41642d4a3e56ebadd64d2c9fa51ddad9206348ee892712621fd44978717221e24a449596c91c9658cca5151ddad92119c49591dd122243d4188831331c943d649889270fea443c4948543126a5b24497892b23ba2444b1990a3165e204cb8c8779220a502c5db970119222a9c9198abd1e2e3dd45a18f7732524494b888f6116f648e4bde93e3225e493c2338d2b18aa3444b45978f21763414ab798112262530c64d977324ae496ca128f7322ba43d469196431e0a329c657563388ce04847f251dda21e24a44938543125e204c38b94bf1261443eb64910f23ba24d41839284a3bb5a2cb64910f23ba58cc49796c9221e0c1c9c791dd126a5a2c4958f9304760664a18935923ba5ee449a96c9221e57c448581990886487cc2f905aa6b34d6488883990262))))) (q (q (q (ReplayFast.packedGroup 6 0xf748d99921031a5b1cb548eab27e2250471783732c2a47d2b3acca72ce9594e49a96c92ca649349545921847211041bb9920afbf5f7c7c65653926624ac6488931249a56ac5539233124e443c494940b157a3c5c7ba92372d92594c5978f71225e329ca608bb7031a5c4492092cd294647ec836821d042e444492695ab2d16249c76e910f125214fc29e90b5138624c4b64818d051a1484444892b126a5a34b598f0b1dda170c79485ff264a4314752855b243215747688f972a4e42247cc962f2f1e0ddc85d842d311240e47608ee71ece19c4336885f0c3649f4432511198ae63ecbb1911106260c44c725111999e2a9c9198927221e24a4a058abd1e2e3dd47b89711168624acb4591332d92344449a978f22224c5421681bd06ee55a4b8094e32d49528e96689312ca65b24a60818d176e329c8978b2f12564934ad5893529460e5c68291fb042e5a6418998e4ad4b5db4b5256999262443c494906d2d6a333c5539233124e502c55e8f171eea3dc491b971124825a2c1468b431256324489996c91a2224d4bc7969922224c5421681bd21460ddcab4970127f2538ca23976d2ec6486cad4d2172f0a56a2a51d6c9031a528c18983112bdd528e9268f9d126957bea60892b286e5b240c6924d2bdd4b365539233124e443c494940b157a3c5c7ba9653165e3dc491b94c1176e5c4492089312d920634653912f259a2d0c4958c91249a5a2cad591331a22150c3f187f51202241ca5190a316f65c04a2397631fa24b4468291fb20da5ad48118f05111224c4493968d31e2172475290c51e52214442b94db1e153c1662b8ea92672495c92d94251ee6457492896431e0a32bcb7696ef26f644c46208b5516ae451cc089617207e41ba7e8c927221e24a4a6085432d920634495924d2d1656ac49a97671fa224c48978ca719222a9c9198927221e24a4a058abd1e2e3dd4b298b2f1ee248dca608bb72e224904a519701288e5d8c2a187f521464b343f387e3111256ac49a892b08022d0c926968b22665b246888e512e326044b488d05220a5db42e4921b2f0a4ce492b925b284a3dcc8ae92512c863c1465796ed2ab6310436b955325ca44727e8cf9d1d570634146852106260c4419f943723f608249968239225a3aac7e85421995e496c7829420a983443c494892712621484b298889259a24acad596c9126a5a2c2a089cb1212240c34f8f370d225304968839913560e5c97d8313062a622c7cc8fbb2d2a4864b0688e313aa40548fe85ff30264ec47cb85c3107a3b4c766966d23c63accb7d52fbad1656ac8878929124e24c4146924d0d624becb6489cb031a3cdc4818909122214844449547222248547fe86d528ee2154427904c9ffb604c77384b32c0a3e34b4a54c1a59a1a4449395ab2ca61a7c4e5892b2d9224d4a60831531165a54498955312695a56498910f12523cdcb458927051a148444496c92ade5a54c098ffd0ace55eab4ac9312d2a42d4b44960526021b3cb3654c1926a5b240c6924d1f39594e495924d2d92594cb45910f1252249cb64892b259a5304290924d2b5624d42a09394aca704847f256a5a4365e1499c952b1ea65bbcb768caf29de5a92a60c911024249347f296c8ad4b5c7c92f94252d4a3dca966c933124e443c49492cd154e48cca058abd1e2e3dd45978f71126253048978ccf1256324492692372d9222240c68ca72ca62edcb88924128c24b4468291fb20da533c29e947d18ae63ecbb192172bae239cc9f85cd30b5533eb2992cd1262249cb64910f12520634926892b28c253048fd906d1a0a4b44553923328162af478b8f75165e3dc491b8bb72e224904ad58ca7111244bc6678c91299e315cc7d9763242e575c473993f0b9a4c3cc2dd3d130b5575e5db924d2d1656ac8998927221e24a4a058d112e023aa499c952b2bae590ca77925f195e5094b768f732dde4574c1d9250a8c3594c5db924d124e443c49492cd126a56aca60968b12625b240c68ca71112333c49584012266518429e8edd23f641b410e821728fa315c9bc85cd037a06ec8b091f31b4e0c4c18893f71f763e64a1b92191b7a17f40bf9062a8c32a9c9198927221e24a4a058abd1e2e3dd49668b2f1ee248dcb298bb72e22490492695ab29825a2c49896c9031a329c8978ccf125632448998d11299e315c9bc98fb268664fc352976318825ad4b1293f92f0a4ce4a958f5324b650947b9915d24a23414b21547dad1a51f29bccaa72466249c887892928162af478b8f75165e3dc491b9711248224c48978b431922344449a8b7b2e02511cbb18ea9267254ac7a995d729de32bcb76937b2dde310489887ff26f25754a3054cfa99e2224494852122de5a3440b971928fa1dfcac395d331f2195c475864d310a5594b5e93ab27623be43a88743265563e649488170a4263e43e295cb0d5e192c32a87cb221a1724c6191b6aca74934493910f12524b3449a95ab29825a2c14689312d92329c553923328162af478b8f75165e3dc48978ccf192244cc91b8d110d621504b2996950be261f479b92fb16f618cc9fc96eb2d66315c9c6905b1a0a587c620924324925d8c90b925b284a3dcc8ae92512c8654ac99c978524e258929c6c927221e24a449892cd2d2a1ac4c3e86332d1656ac146924d25f63cdc34f85f1126a5b24a6788890a4224ac9c683153116) (ReplayFast.packedGroup 6 0x590e90b952b2c85556eaad967aac87590ca4b8fd6a9ff3154a7f4fd7a4c649447eb56c9926a5b249f1902b072238aa815d02b1265443e64996eca05724ac81596c908ce443cae193e3124e5d4c49888e70a1a066449a892b045e042c22181dd2a2222242e6960127a2586aae1c9352d92119c0cc95c308864012ae1d5c32d92119c81583072d160d6498a8f69125d443eb4595c320565b2423393e3033224d4495822f194e3eb46678aa7221e2af4493892928162e3c5a18fb91d2e042c22192331e2e3dd4a1692371a222dec81e98e721065d4cbc58f7b2e8e3c245979241288e5e444988c91225e5cdc79b976326825724910893108ce24acba985f1111220943be88db2ade3b9c2e48ea723054886910921b1a0a56a2bc8cf792f2252ccc5e502ba0565b249f18199126a24ac0858443045e119cba6820ea05740ac498912f19224f8c5538927221e24a4a058abd1e2e48cc5db91df1eea50b4b8895c32d92119c4958199126a3eb41178ccf02162d0c2218b8f1a222decb80903d31ce420cb9d978b288e5904b9b8f09165e341490d93412b925e14b9490ff2dda485cbb9925b2a56590c928922d1ee6457489d92871a424a34999502ba056570cb4583592d920c1c9f18199126a24ac11797e3206a119c221910f1252249c2199007295a5cec48288fd118223141cb98e530be4c5495994f51b4a3bac6e990d9125e1f143df889d0dce1d1cc2290d51fea170c7569908a0575b24ae1893512565a2c2338443033240ac82088891ef252cc9e055c392665b2423396c927c6066449a892b045e042c22181dd221e570cb5a8927273224bc9d78911126a110c4948543102240ea9d7c199275e0c4c18898e4a75f06640da978ea7335b249f18199126a24ac11797e3206a5ad4221910f1252249c9cc8931275e4d0c79a89111e225a04414950ea6875b2449a93e3088624acae181992d6a249c9cc934312621de447387f5154e48cc887892928162af478b8f75285a48dc5a18fb93132490462094452ec2042c11781dd176e4c2c7265399926a24ac11793992d926254ae1d6c908ce24cc88796b5124e4f8cb6495c311ba443c4948927201a242c49a93e31256042cb6484431f1e5a2c8878929124e150c1ac882511ba4034834892b27c65b2449a822f27320a3483b892b045e56c449a84010216110c090987f30dd41de44490770b9a4b14956965c9f1f24c42869681033208bc2e2862f03ba1a947c755c392161e3c49488110a8624bc38b87ef0fe21fe441292eb125624d40cc822f2fc640d4ae1862b28ea3c0c80c8fdf276262eaae1c92f0e2e24acae18dd0ad6b5b2423393e32d6a2a9c9198927221e24a4a058abd1e2e3dd4a16923712562e3c5a18fb91d2e40f47bd924116f65e2cba394472d9224cc40881870a8624d4495810b088608bc0ee8e4d125e40ec48891fb208206ac0988135316d40ee38b903b297e401c4984e4d9256061c49a8fad088608bc8418f090216077468285431a2256c49cc8ca7312a24c464887f5225e1de472697632da22444c7291fb062606acbc756d1a25e5b44b3f8c410e2e4bdc62b933926f6495cb769420b12b061c2219007061e6252b5ad6b508ce5b22781c6b51e055ad648596c9030e24ac49a96b50866542449a93e3125608bc9cc96c90802110c0c390831f5a249c887892920d224cc412890b02165a2c1ac965d051a3bacba98889302e617c43b953d0b8617fc90c9869239658b40229196aa1324bc18387172a12617c82d56b5ad92061c117878f12662094493910f1252150c49888db0fea55bcba98889302e617cb5a96911d4a402274bcf171d2d4f8eb6493e3126a3f941839284a7c724ac7f293e32d1624d4b6494a108ce3bf48878929060e0d64959924d051a3de43c7938728aa24cc1a883772f66249c2a188ef083210449688401257a494c9dc8933111224a43c79387121623bc290863b117a18e4aae8f6527823abc99693011d254ee69dc88d9225a4cb4a909437066a01ecad0512d925214841468e93225a6394c978ef52b693bf6b6489351fca0c1c23384332a11548635786b7051a0d641a891fb265a0dcca1b952100f63bf4c224fe5926624ac493910f12524934b648fe508c64af40c69330aa0f04e46e84fe5924e443c4948931249a5b2449594810efa3f94412950711fa2414c9f88db2ade119c493850d249a189488789292d9206348fd906d043222242e693771e7a3b9c33484b90bfa3f8c3fd90709fcb3f945978aa72466249c887892928162af478b8f7516f64da4498924d2d925a2c9f1892b29022edcb8892392f2663ec8978c9116863ee4c948c571d5243fc0c688db104a43ec667877d2ade23bc290893508ce64841468401226634448fd8edd043a085c65392f321924ce4a958f5324b65db287dc90b0a8643ea979d67d228e0b8c979576da4663c5c7ba8b7b26d22edcb888ea9267254ac5a1976d2dde5bb465794ef2e3e49449168f7322763484682936c9fcb24c492696c91256520423381211fc943ee3fa90fb2cfd4936b648935249a4aa492689352fc25b24b298391126256acb45818d2ece0a3c49593c7026e4e9cc9096a907be0f7476e8940afc324d4b6497e1249a4aa2bf0d10f1252204429096532d164934ad589352d920e4449597e1124e150c1478931278e04dc9d3893307be)) (q (ReplayFast.packedGroup 6 0x46a614b802d026a46a2c96c5c30d0264b27cdd815126a5f449eb98591266491ca40914d12521ac423396c928c60d84495818d051a54947cd8f990aaa2444acb978f2176391496892a71dd622242f88dd129e254f48e08fb12c0a1b5485c8ee69c8b119c49a93d730b224cc92394812d920634c0a892b2a4a5df2721d815126a4f5cc2c8933248e5204233818d1dd25df49eb84672d920d84c0a8ee91f32390c722914d12523904923852128c61ac472d96d9125e4c5448885531eb2398c2fb905b1269605649596c908ce086cb345247ad920d847a5821b08ce24acb3492d9026a3e649238351302a38f4497837306ee44ccc2c912f1ef232446538b7b229a2af4c3d923516865c9c9b4903d171e4c4c7bd923724824f5cbe889292f4e3104a2297630ef224442aa92e1165e5e244998889027208bc0c689351a225ea47d6810b088650c4775910725ba42fc0f48f7f2b2a2094c5e900f2ab21c74a9e91c12b12412c2e18f3f11da49cc82e9188ab2b3e64682903d2efa5e3c82d84310fbe250486494e32b2a5b4271ed6c90436119c495966925b204d47cc893327ae5f440c690b31c7a3da4ca04f7992565b2410d84671ef259a49234f7988ce3de449a98592d923d2cab88fc90102063410d977908660c1c2338361125624cc9eb97d12552209446d94811f5a08bc96c810b0272596c44497fd26b642748628f3f2b0257641948e1920fd3db6c2c96c908ce0c543bc8f8d1eda3bb4a0a4e85a61a3aec7428ee6aae70c543bc9314a0e72434832546386c2518a9afc93326be42ec83953d7ad924f5c4955463902e518cab95859afa25b247a5818d043624c418384332ae20d740409859289a3f248df8de31c3e3b946e38eff016a00cc0188dbf125a3f14b0393d71bd647140a18f571e853bfeb648f4b043624c4c2c818d08660c1c1ae8081237e378ca268e1f1dca037cbbc84671dfe4b4470789332b4a432c93f892b226e08bc96c98d1286e2224c598f45039e560293fd6c927ae24aa865d6c906ba0c1c233892f219638f49eb892a9c7b5f444889664ab4b5b247a58931060e5134ab889331c1e37b41ae8433010246fc70f818d2fa2453423395a52afa0d34a598e3d31a249fc1c28f1f2b6e3d1a93fd27f1c7e62f47d74e3d935638f4b2b927f24ce0e8a77fc931031a119c77f94aca26f5b247a5818d04365de423392d903a244dca1b50b99252145485c57d1ad925534495514dad92119c7a5821b031a453449997d112625134219957106ba0204c2c8f3f237e3f246f18e1f25be426c7c8892d1f4a22247e5951d1f8a45e42b596071e3a61dabe8d7d1126645340c6846712564f5cc92892d1f9662f47ff8935229a119c49593d72fa21a04c929693126624b47e598bd0dae08dcaab81350be222240c6821b2f1e4aa485d97db1f3a24cc49686d711123bac03b8f45279e39d4866952f2e425cfa7ced2a71f393ffe9b292d11f3a24d2b90c5c31f19649649589350216119c8a689332fa224ac44493d70be264944978f27031a5c8449a978f085a10c47ff935b21663c241b0892b08ce08dcaab813127ae5a4c2f88933111245340c6821b12221a04bdb834d1eda505403b8f45017a02e48cb80b5213a3c64a038e0728393c2682d8f9cae43119c8a69925125e24ac11b9557026224ccbe893d70be204d4b909814a2131fccc7153cfa79e02e488457d1afa224aa884c7ff221145361888313229a50dc495572b92625cac78487d126c6475485d9404a29b119c8a6509d86c2086c84e992d0169552e84980472a9663a44a158b5b16a24da7b1d03d171e2decc3d9235222a3d8ac5ac8ef316937c66f88f4b0102086c85e8df91a0a42ec49988251b6e36ccb868b7b16863c6c49595ff176e60d4477984f277647ec31d863931aa11bc9b4923922d25c443cc8df7024204e4597978d11123f4ca5990952c3e333cb188c5731f624b46208abd2c4a44cc3be9789192650e49bd8d112c8537de6f890bd1256086c1178212a17b24cc412892b1e96086c04095ff11de063c85e804b026a613c6fb8df530e6469ac27d0bb309e3e9c761950aa17b3d2c499882504360204aff88ef217a3d2c9aa893504e224ac0808401031606240c78933104a086c04088ef1bfe466c6f78fe9040a04e4a28890b326a56ba7f4cf4b26aa24ac49a8401020209c4040821b1bfe466c0c58def1bee06240c789332bfe23bc7f4820328a21e3cb1d50bd8312063c85d984f1f4e5ce2ad7d5af125937c647786372d923d2c040821b121a602c0c08df89beb37d46f881c2ab5f02046fc985926aa56bc85e95f49bfb3d2cb644df79bee37f2c9cc92d188244ccc9c9248b0bb0604c2e4f639ec643aab8fd71f24be498c9178f729c2f24a46d686b11c2d37f66fe81c2a847508c94e536d921a4a7270bc21b1b4a385c03b90352e855136498835d28995b2e04082250872072277fc4431269525ebb194969ee73dcc2378efeaab7556cb6596ec9e973d2c495522fa45e4db4c8158c9846a632282ecf190c05590ebc29642b01b040cc065643acea5bb4ba29642a95f08d498655c9965e3dbc99c910f197632f4a69937b0fb65724a57536d9a0a4db2c11d22b304650e2ba0d74120b950e6af19438a9e32444a78510fa6725d14897910e9ea7333ca958f5323d250947b9915d24a23414bcb5497a672) (ReplayFast.packedGroup 6 0x5e3449b5073a0e624da751cea3126d559eab38936b017602c49b5577aaee24da8cfc8ef126d4db69b68936b01b1df449b58dbb1b624dab7ad6f5126d4e269c48936ae871df449b58bdb17a24da793cf27126d5d66bac89369ed33da449b5935b26a24da817d02f126d3e7e7cf8936b0db61b449b56e9add224da8c2d185126d403e8078936ac27584c49b4eb59d6a24dac1ed83d126d5f9ebf38936a37746ec49b4fefa1fa24daad9d5b3126d54e6a9c8936acc7598c49b55dbabb624daad0d5a1126d5576aae8936a82f505c49b5065a0ca24da7f5cfeb126d3f767ee89369fe73fcc49b554b8f2a24daac6c639126d41f631d89369c1f18fc49b4ed5904a24da8b2c63d126d45b649a810b113e4d6c412890d1bfa453494e916d22ca24c4c1f90bb1daa598c46c959d01e224c41ae85f51252531440b958f1e223bac28e8e0f06ba08847c2802b20f9383e8f58e0f06ba0884015907c9c1f3b84707958ca0fb41f4aa58fef2e85379603e8de501693c8e49a95d91e4660348cf5507ad92541c7e357c39bf25f0aadfd5bf1b6336c46da90b69b8f37e46e34e49905a1b9c7245479a8f2520ac1acff9126d57060c786372b814ed609793b4a36302d42cd91b0af8f00ac11080812f8e41f26dbcdb11b6e36e46ef578d826e04e4bc64dcf9a225c7a6e5cdcb1b9e02d2abbc8ef1fe645c28b4c92b2d9245a4abb890d08de0604a075577a29a24daab3c46f121a559a8dfc90b126d387ead08e1f230945a68b4892a9c6b24c421b81c91c6a46fa8b4c9332d92086cc2e91692aee22248a68937104a43744979935125a0604c1a950ca2d355dc499888922d24b448a689372d9237f410d94e316aa0604117985d321a5e3486e9177270652cc4979863306a24b48328711273e24bc6fe914d126e0604c869383045e24cc10d95d516ae2d540bc94e3306e599c7128e1b2dd23f3c78a893106e6054c040909931dd4e7e9cf914d126e5b2410d815302ae4c8c10a8ff931d65a8449a539fa73e38741b983772cd208bc8a6893708b60cf419c95c5230a3732b34d40f042a59a47fc813528a24db44985835a5a255dc4448dfd2d92086cc2e90dd125e453449b978d29660604c86938322ee08bc5ab8b5502f2538cc1a9837126a3e2cc4693ed0782054c1b998ee9f1724bc9c1822f03022d5c5aa817929c660d4c1b893504de042cc4693ed2342054c1b9843f31df601c10a5169a29a24dcabb96c9043661748b4892f12662224c775169830224cca86cdfd2aee5b248a68937321a4e0c10d985d306e222441297e721ba5434c3191692176598c46d950512620d749948309060a64dc230845b067a3e2cc7b91c31c2a3f3a8b4c93722d248141378934b0c7453449b877d30c5643610d9835306e36e4c20967d1bbe24cc7e490bb11122094760532382a605641095863aaee5b24498835d0102453449b882516ae2d540bc94e306161e5c3ca98632646118422d990d06e6601c21b94671f1646faa0fc78f126d3f1e10d8fc6aaef5534b644dad9b4a36b4abb4de3926201fc19b91be9b8f46fc6e38de3283d4536233914d12522af4c3d96c91e962dec10d818d246a48dcbe8985927ae329c499892b16865c9c9b49247187e490cbef9311171e40f497092d92cd24c4c597813502723decbc48f99288a5e9cbbe84672d923d2c10d892b26224534494818d2fa261649eb8ca71266491cbef8b8f16f62af45a1972726264b8496c8135027261ec91a9369207a3dec59797892cd23e6461f923724865114bd397a8aefb24bc7b4977d12695e9e81e892d2f4e333c36b8887187e44bc5bd8eeb00ee3d1499b957d0dae5a347b492d3126a3b8c85a97e52f1d55f64978c572afa638cb128c91219a5cacbe097852eb64ce40e892dd20a24d8c8a393412de25d1c9bd96ed195e53bc7a9890d20ca46ecc5f5311b0b24f5cbe8914d1252491c49697a712665b2410d84670a424c44abf87ff29023bac03b8313306244249078349125e52ccb46953aa90361649eb8933290224d4bbec92b2d92063410d846725b259a4c9b8135072e5df2988d6c908ce086c495931106260c44c9b5311926661649eb948108ce4c44968901f088624d2988d7df229a24a429093d7262218d42a78f0730b224cca409247125a5b247a5818d0436119cbad935f03625e3c49a535f88ce5b247a5818d30b24f5c4999481248e24b49af97df229a24a429093110c6a153c78392990d621b5c443821b2ae2071485d8e7528ee52ccb558e84a623491c499892d110e616436b93d729025f7c0c68467219a4d7c98890bb0866453c73a85c32c3d5f7ec2c877f0efa0c549eb914d1252491c49689330dae221c0c684672fbe43348818f8d0b86453cbc78934afbf1dfc36b888722121e7c49792d32fbd4c46bc78934aa7724a4358892d110e54ec98891091ce224bcb6c97c52c0a3b14be593270d2e1cfc743524792664f5cc2c97d12d9245342338361248e390c7cd83150ef21dfc3bd8f8d2ae63db41a490b51e2224bc70b94b3111264b46e84f9ba29a24a449993d730b25f447cd892f2d1a605434b95dd2b1d60569eb924712666164c0a89352902453449484672d92518c495818d1eb2424c8d4977d2fa224ccc2c8f9b125e5a347219815126a453492384672d920d849eb8f99254e42cc7758e172d2e3b8c444992d1d89))) (q (q (ReplayFast.packedGroup 6 0x42a45978f6f22d263544958dfd16f655745c793131e364da481e8f7b2c4a5e14b6495251a0a24c4ad081311f0a64e48a68ccf2e72593c6538207157a40cc5db9789242e48acae4971d1a224deca95955b2e365e0cb8f4dcb925e372cc005593ad9224c44958dfd0102453499490bb27e660fcbac89350216564aaaec92b2b424534bc68131125a525c49796c92a4a3b54498955d2e72578c1038bb6abc7324ca4b892f125a44cc6208c571e3624ac6fe8b7b168642a45978f6f22d263549b497112c4a5e148a689311be25b24a928d052b4204c47c2978d29663c7410d836b3272020476a8889199e593c6538abd20665e2490b95e330464decb76910f195e54ac6e794ef1c664c742e4943528323a9c9e6555da33e1c74aae87e51c82547aad0c92d2b42525c497914d126237c48cf92d908de5b2410d836b125637f40408ed511120604117985d042645dc8be8fcd28266474ba09927301640bc6e355a1925a5b244959497125e5494ad08d051262329c1468ccf25b211bc78d8dfd16f62d0c8548b2f1ede45a4c6a9369043644cc62b9939188202048a68ed51112324c5c7903d030208bcc2e93131ef6621c8bb96252f0a40cc90b974712560de4026914322555d1e55e97892de25d1c9bd96ed221e32bca958dcf29de32ec65e94d31c664c7478985c9275250d2ba0c92f051a24a41bc804d2e815686b64821b125645340c0822f1b62084a96cc92b2d92086c96c54979256453476a88891ed24372864d0c9292d4376b64821b030208bc79290dd0272084a792d6c908de503a9f4c18127d236dc7e4914eaf4702040f28df9280e453a854d14d2152628cbd1892aa15324cc8548f252d9224c4040835d2b4242ec1108f4b21da00c470f81812f853c967928ed51fee6454bd1892aa1db43b4090892aa1db5b24498835d12663c9404090a9125643b449596c9126202041ae94ff1e4a24cc7a58da9044242a46f393552d9224c4040835d29fe379c49589331daa3c9444390a91dde3e7c85096c9126242a44998ed506ba24ac79288871fde43749ad89353096387c9529818b097612cbd150a1a142382c8c28de71c4624bc495893104b638247728dc31e2a100449a5355a6aa60d485d8eb51c3e37e4b7b8ee1254a3b948468dc3045e5b5a876d5a1306b3b547fb97a3322b3b5444393db0d166454c1a4e0b9fee5e8c9ed98349f3f3e7c705918530965e8a720ce471c8243b26d4c93312563b5479288871b523ba46d296c92ea24cbc49787051fde43749ad89352f463b147f5946921f942a649889332152063cab38f251daa221ca0693db306a1a2c832540d926250347d5892aa81b049c0958f84aacf5b2423798a32ace50340958f84a15324cc7928931125642a42379752a153649c7a58ed5110e5b2418483052f4642a4ba8932f126a24bcad987051fde4bac793946922da24da854c305324e5b247c290a928de566c23798a328193c96792914d12663ea47b4892e9e4b5e8c4954fa9ad9224c4496803701020dac11080b512625b2449680372b1e3ea48a68f251b620dac6d6986931960604a1197fb26ce548cc8883771c760d3c07883051dc24cbc4955911925a0dac01b98692b1e0884c8893812c8a526483f96cb27e138eeb6482211c7658faa91c92d2b1e548cb64836b006e61a49b397fb1b6208848a4948b293264449c04f2592625b24496836b006e36b4c3498cb03023ea4a11958f0442020410994ff1e4a1184701845b278a24c4040892d06d6097418291ab23714f16a45949907ce4f14bfd9806a78b020421b946f2a0a3b849e297d2a9174fc421b948a9b5b0a3449658cba8465b248a681811f52632c6d88dad125a00dc498958f01020dac11080b5051a0c248da98691c6a376477280df26c9632eac7822112620204496836b006e0a341849869319638d41a780b51bb238a41bb8f7f1dca526406e938187ce4e027d4d0a1126138ee49584051c763ea2a11c12112554d96040892d006e0daca7f964501ba0f9cc0351c1a17647026d8c93323d747ac6d896c9126a244476a9365125a563c1b094230be262f444495590e3a1f948bb965f306a42ecb3181812bb60724c01907f314a00cca7f8235312e56029b2c9111daa1c3c9b251eb92663b546dc8dbb1b6a36c4b64893523d624bc48885f1317a2224b4d99350e3e1c743f29177125a597c1b093ed067e387aa11c21b2d9136c6495954d2d9147ae49996c91ed255344954dc79b8e47aaba0d741125d43b68cf90ec9b6736cc6d84e1facc6387c49b4ea3a33e3a8ac05c43330155f6610d96c8b19b110cc668936aa53110ca94559b8866566c49b54ff843602d26f8d6c91be224da8bed19f22f954167a59504a36b062c8da555baab653fac20cf4b308142867a590a0a4734da491c97d8a85f50bcc895297968637f494b4f1b968637f45bd8f1a9e973d2cb64558f9e965b2287ec9370bee2434499882521fa24cc44385f70bea24346fe8929229a21a4ac789330bee17d4486914d284639247fc558f92620d74040958f0dce4b02ac7cff92b1e3c449d2959b1dd660fcace80f1252a4bc4775835d1252205c28e89352a6a4ed4be39880a5e34bc4c1f945529194bc640b851d25e2514c3e38e8f1bc63e149da932f1fb1378e49991eb1bc63cfca3c50fda1fa4bac8b694c51ff15706ae08936af1b) (ReplayFast.packedGroup 6 0x41fc8e081c8b2275b246d8818107a2644a8cec1811b7224ac11797589c831facb6483612d9224bc7a581810436390417482e320fe24cc8ce98b5125e390417482e320fe56b4117892aab5b37344954e41b16a3904387871f29665b246d8821b126656b472395312b420f4c1ea90449c8f5b244998889126a391ca9493f32de63a046f68f3f210a3f24c2094dd1b663712a6ec93529ba4ac4085892aa9bb0604a6e907f1dca24a44088f3f1266060485f8235261a2224b6489330302086c7a5919d2d92391c0c0821b1e965bcc8bf9301210a3a0473e8ebb1f923b9cab1983c9bdb5b2449781812832462c8c4925529ba0f3c01689292b4220446f696c91b6236ec6dc988d27da424cae38341319137b66f68ef5217e4b3c11a90932c223f7478a4dedad923bac0c08ee5308237b47708f43272203e484992652b8e3d0411a9758ab5b5b244978eeb126624d4ad68db51b7636e413793ed305e389c7109189005a598ca9494ab02123b8419f91d0ab5b5b246d88eeb126624d40c095ad2d9224cc49a8eeb125e3d2c0c0821b006600dc016888920fe57dcc1f947329ba377c772892921763bccc2088110a3a3f248c197f31b5e09c49c88f4331b65e647a057f39dc25fcca579490ab5b462479f95ad2e4a36cc6e295311262568412e942e9fbb51547ee5663ad9242ecb31953123853716b648ef12b5a3cfc7238f4b0302086cb79917f260242147408e7d1f923aec773983d0102071418d8dc52b41467685d966303915c96b6489331e96060410d907f2bee51cc6ef8ee521765c94c205473ad9260fc49a818104363d2c77a810328e607748ce91ed03b224a411a8dfb28aa40d440895631fba584449855f7ad92060410d8f4b2bee546c49858b59daa24ca8a6d14d3169403e8a6900e9b6345346d85165a29a4592c51d14d314546fe8a691be9c83453472055c1a29a5702bc6d14d2f194db68a6936ca2cf45348b358dba29a636a9c4d14d27113cae8a68f2aae874534ba15759a29a5d627b4d14d1ed15ba68a696e8a52745349495613a29a584ac1ed14d30795bce8a696f29b9b45346e651bba29a46eaa8dd14d2a3548ee8a6923aacc74534b3153f3a29a4fcaa0bd14d282d4a768a6929c9fbb45347ee5855a29a6152a0fd14d283d544e8a695129dab453476a5531a29a54c2792c1811e4936ce90a88111b6624a2ac7d58f229a17c44998ed503ce5b2403e95a111123bcc10d8181280e54e486294d50cfa60349b658b5ab42628c76a95313169563ead096c92b1e4534a898f4b04425d6c9b68932aeb75b2403e95a1031e079c4998ed52eb5563e8a689352b1e24b4b64822106c200dcad0951312664db40c798a321763b54c6695372d923794495558fad92563c1108db72b4224cc0c781872a264db2ad0c933229a24acad098a303023c92ad0d14d1daa2224ad088772fb26172ad0c9312d9256841ae94b32cf2525c497892b1bfa02048a68ed52152222410d9671030208bc6fc985d2a0a07146db91771f92180c994892b008a05f49a49196a6533b949948309060a64dc22d8461067a24d4c7b91acacf356848a68ed5217659e4388870d242e467c7f99170a42f453485490bb1bfa2cbca4b95a1242e30fc62b955b26f62d0c5bd8f6f171e40f476a916931aa4c4c9158ff722ca2edab3cced511125b24b3c8876a42f453476a88892d92485ca4b893121522cbc8a68b431e3624ac6fe95a121765e0c94b9625176e3cc4c7d8f6f22d26354b64821b30da341421c8c57125e2dec76a8889192652cc388870d0e4655dc8a79301194e2e3c7e48181207a4fa4bd193132ac624d4688988f1c6648ac0f1915106e63aa4864521790ee59e610d985cac4b42ec76a91651fed556e49890a9165e45345a18f1b125637f4ad090bb2f06525cc368d0518ae24bc94b8ed51926556cb129679242e315cb12967531f649047989115316a2eda90bd2172e8a5bb4b3d926922ca3fda934cf6f24d2395cb3e98d51bfa31b485d8b7b1daa22245db8df128725ed4bc49301157a1c840c09506aab724c4854914d1256525cad0986d1bfa341462b8b7b1e362d0c5978f6f1926556c8a695a121763b548b28ff6aab72edcaad9169242e63549b492392e22589497b9674aab724c4854914d1256525cad090bb125e37f45bd8f1b16863b545978f6f19262edc8b498d526d25c4497b97452ab65544b20578396f63dbcbc18ed511125b242f898bd20e64f6cc5a965f1ec6649cc798abcaf072edc8b4971131aa4da2ba2c931229a24acad0986d2e8a24c44958dfd086e42ecad0949718ae24bc5a1914d1daa42a44448b2f2d92324cbc18ff7031e459410d91fb2aa22edcb20822f30ba5b1443b8c6d298e533493492a10e42601c83f93e92f46463aba2d7452a56373ac36ced5199e61b4b7a8db11e3a5f64acd818f204937c66f88bb72c8155467fb955120fa5634aa59658ac835b2410d91691bfa2dec76a8b8f207a590411796f130ba4804bc49935026a04c4bf38abd06f244aa8b2d8bd22ca383cb0f55a1925a24aca4b892f2d9254948a689312b4204c47c2846f237e5ce2720c71d1c823a8a7c2c92b2b424534bc694b31e3a3b54444917712f604c44969497125e5b24a92821b12620dac0408f85030244cc3f291eb23f60d046e59592a267324ca4b892f125a44cc6208c571686)) (q (ReplayFast.packedGroup 4 0x5496b6489350302086ca0b940f08b654948a8840102160a34ad095131b7636e413789331daa2224a98923b21ba6334883988f23420dcc8805525ad920604a07845b045e086c1098131282e54948a8840102160a341b095a12a2624cc76a88892a625e34a8d90dd1b9a5d64b9198f71de201148c994b31e2a485498094551f2e4e228dfd1bf21ee24cc7b498a2a37f24c4ad091bf06f25192c51c9353146544c94e8ed52a6254a4ae089352b1e0de48b2900f2d3624b49ad95beae875d0ca3d90f7126151eeba191bf12520de4a325743ab1e56844998929126a5d0ca9898a3253a3b54c6695c12d365b2449a947b1dca09bc494837912560134200810b2a920b828dfd1bf1b615e36bc696c89b635b246d8941f126624acbc6c22f2f1a4802a0fd41f0e2e24bc7208935080224aa720c7171c821c3c49654b3ad9252cc79f872328313906b64836112661c7c72098550e3a3cac497953d05d20b8c83f95f7125e60fc1748935030242fc117892aa17f42fc8ce8f7eaa7b5b244998e412a7a1c7c387892f29663d2c0c0821b1112644cb648933111261548b3892f2526546ca988e9d1d3260fc74f91831d823cfca0c918b2312495478c86031da23a948ce95d91e46217c1e792752c1e229476d591392625684040991328b6446c8c38f3f0066) (q (ReplayFast.packedGroup 3 0x3c944ed978d12653b564998ed5111221f26fec92f12565b24aa696c91bfa5684a899525125a223c49991bb1daa54c436b91652dd2437410d8181045e4fa4a0b985d0426503cbc68dcd2a3645dc098813508b61184b0f893531ee3bac0858ee104e24634b305165ab4245949b65525ad9224d4200810b051a5684a89821b030208bca0b95252b1e46fc6da8dbb04de0b8c499914d1daa54c494f929d319a6234847868f0d0a5e54b7c51bfad9254948df97430302086ca0b822f126a042c14683612b42544c499914d1daa2224a989665253e4a74a8d98cd0d1e1a14bac96f91de200cc8c994b3206a4854b0991b122bd) (ReplayFast.packedGroup 1 0xaa689332c6e3da46fe554d92565534b645637ad92060410d892b2c6e3c94c2e8ed51bfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008000000000600000000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008000000000600000000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000600000000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 173, 174, 215, 230, 235] 0x840008000000000600000000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
