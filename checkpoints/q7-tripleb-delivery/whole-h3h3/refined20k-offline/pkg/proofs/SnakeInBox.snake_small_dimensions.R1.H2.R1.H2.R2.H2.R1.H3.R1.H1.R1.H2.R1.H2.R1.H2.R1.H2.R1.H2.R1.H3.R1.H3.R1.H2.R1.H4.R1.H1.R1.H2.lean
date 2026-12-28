import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2844f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x11f80e)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1da3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xce19431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x111197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x11218f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x120810)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10a17b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e80c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b45588d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea39452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1141a1) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c678af)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x13e2644b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbbd702de)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101df)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1161ef)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346584d)) (.fork (leaf 0xd619c32863) (leaf 0x128820))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbcd722e2)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe61ac31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1942a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11a804)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1181f7)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10e18d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x117197) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11318f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120890)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb956b236)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235464859)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844e899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x114a27)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e88c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622b45582d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de37c6788f)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6d05a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11b806)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c45782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc05792f0)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xe61ac31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61bc3584b) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc3d802fe)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa25449815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6388f)) (.fork (leaf 0xea19431845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6704e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc33857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x1101a1) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1141df)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbf57723a)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c62855)) (.fork (leaf 0xd219c32829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xca58d240)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc35863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e23c4580f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0x102151) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1131ed)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1822844e821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x123896)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc06182830103a10fce526846308d6029c24a81f287df290c0b684f904850de61848378878b084c3bb86d70da10efe0b68482877b294c3bb83a393c627121d0ca430dd61cfa1ccc3e307be07ca1cbc3e10a8a0f4a0efc1df14850e560048a0d134a27c4512438594a627544f683848713215458c8858870f278c4f383ac870b294c4e58b29138d0dfe51e809104ee03f21bec93b127a07521bdc86310ba07d21a6c8f511da297a1a4c349069a0de618381d086df290c3a48b050e850db63098a3d02020d9e093812903e50d9643b887b03a90d7e1bf837d03a10d4642b8a4683272924452819311510d3651e834907fa074415e8330869328f41fe808701f10d0e1bd837903a10cfe1ae836103e50cb678d8f2a84b309646ac432b84b2355a194c2591aa90c9e12c8d52864b09646a8410f821e31aa191c10f18d10c7e0878c66863b043c63242ff821e318a11ac23518b90bf611a8c5a85f708d462c42f9846a315a17bc23518a908e611c8c3e85eb08e461e42f3847230ea178c23918710bbe11c8c3685db09ec5eb42eb84f62f52174c27b17a50b9613d8bd0859f05bc5da426b84d62e92166c26b174509ce1398b96850709cc5ca4247970e0a0c1238b78856b0a0c5ba42b3946a0b3a158c8f914950abe16687f914990ab652588e1163e2392155ca3f0146103c08c42a98606133a152ca4b1116244c46f42a394861d245798746854328f402480f8850f1ba43a34281948e13dc171834e84eb1ab43578a5e84d307ec30288810bf5099e08e8a3e84b335340008d4e8487076c521402f947e0464017811e847f0cc401f8338847330cc1098c34846b31446298170834b310454e8c42832f31b46378173832e069452086fb1485043e62f821718c1041e60381071811002e0058c19180e30240b9800b04be09ec60c810f178e2f5c5f4800b18362ffc5f9417397b62a4c5ee410f9812301c5de8a8b177d002e143810f04f62f6412f8bcb04ea2eec1358bab02e608e411f824304b208d40058f291e4e2cea005c00b169108d611a8b5684b3099c5b0424384b22dba11fc24316fd08e611c8b8e82e709a45ce410f84f6097c0b7826b04e62fb45f78bdb17ba2f5c5e38bc9177a2efc5db8ba5172e043c123823f16ee2de45b98b6702e62d92087cb8717022e0c0878280850f300c5f9428385062d8c0fc8b64850708fc5b342818d0628fa13dcbcd042a2f3a12fc16f04ea2ee20b7c27b0502097c123823f17122e2c5c18b7716f22dcc5b3816f16c90a061398b9884f709ac5d3427584ea09cc1348b9a84eb09ac5d442739722000c5c9426b973e07ec5d042698472097c5c64239848608e45be424384b2090c5b6425984ce09645af426784ce09a47938f25167109a60058b4684cf08d45aa425f8472091c5bd4239848608e45b5424384b2090c5ae425984b2097c7928f23166d097e0058b4484b308d45a94247847208fc5b44239848608e45ad42438486091c7918f211669091e0058b42848708d45a8423f84722d6411f82431e3e3c74598424380162cfa11fc235169908e611c823f1e423c7c599423f80162d0211ccb4f046b28e45a5400b946a2cf2004c00915ce002a10fc00915ca002a10ec00915c6002a10dc00915c2002a10cc00915ae002a003c009157a002a002c00514de001a10bc00514da001a10ac00514d6001a001c00514d2001a000c00114ce000a109c00114ca000a0fdc00114c6000a0fcc00114c2000a0faca3b146e296a0f9ca39146a29620eaca371476295a0e8ca35147229520dfc00b146600220dec00b146200220ddc00b145600220dcca1f001506ae501800a83432804005419d93fe002a0c9c80b000d062e3f1800283131bbc00341878d9e000a0c1c6cb00050606314800682ff1894003417d8bf2000a0bdc5f5000d05e62f9800682ef17a400341758b5a000a0b9c5a5000505be2d1800282d3001c2d08004829b001c2cf80048297001c2ce80048293001c2cd8004828f001c2cc8004828b000c2cb80008287000c2ca80008283000c2c980008277000c2c880008273000c2c78000826f000c2c68000826b00242c5800a8267160c00441258b02002208ac5790011044e2bb8008822315d4004410d8ae6002207ac55b001103ce2ac800881df155c00440e98a1a0022073c41b0011038617e800481bf0bec00240d785f2001206ac2f70009034e17a800481a30bcc00240cf85e20012066c2ef0009032e1768004818f0ad400040c585660002061c2b1000102de1578000816b0aac00040b385520002058c2a3001102be1508008815b060c00240ab83020012054c17f0009029e0be8004813b05ec002409582f20012044c1750009020e0a6800081030524000407f828a000203ec0b7000901ee05a800480ef02c40024075815e0012039c0ad000901c6055800480df02a4002406d814e0012035c083000101a6040800080cf01fc000406580fa0002027c0770009012e03a8004807f01c4002403380d60012018c069000900be0338004805b0194002402b80660002014c0310001009e0168000804b00ac0004023804e0002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc3418781d08c1f15440b6815c82cf290c0cf81670485182e52588df163a160a262ca4b14a213342658a170989182651f829900ae0462301cca30ea63292300c42903a1158e00485630b11106e02780330835047e08f8a3e850f290c3a5828686df290c1b781890e9e07d22fec8cf11aa297a2f0c5e117090ba61748c10889f113c77745f9889e3bb22fbc2e91825066e0cd8bb08b7b16f45e045f5808a013c19943639b860d8c6e245f39c26232470a45f18662034c19945ef94861f2c2e287488bdb1d8410381f5000a07ca2f5cd33046a34c22f4ccff19b6338a2f3cdc310ca37122f2ca3d01f22a3c07b45e38f961e722ebc64b0f3916be3d8879e898b0c4446f449985c61232201c33914e60cd21f8c05f0bae28fa1aac4f9059d0bae2018a4b07f20ab20f1c1e314850b3e2668acd09890a7e525834d0b050a5652682c90a7a118a13dc8c51186297a133ca4d058a1254233425f947a040453980fc847313fc0c684d0846b08d411c829f0f9e290a11cc7d3147d08d614a8a44834b1264529416f87e22324524415f86aa291a0aec5050b49048e0fc85ae821f05740af8a40820f220443e81d4820b28fc1338a890245036652588e31642237a005c1a50bc6043c11a826b189e08e417582cf001605bc12f827b185e30746188bdb17e604145ed8c1d175a036451e4105976a2f240838bdd17b6307c60e8bbd177e041433b8a3e820f2f5c5e28bd517d62ffc0838c14859f0b3c5f28bf317f50bae5f982eb17fe305c0058c308bc7065c63c41a5991a322c2f18c7b034a31f22f1c26b18960bf419182f5832e31da135c2f50bc60ba460b826b05d630022f1cc2d05d230446038c091856307c54b8c1c85d309ac5fd8bf284e7091c5f0426b848e0b3c5f3424785d2178c2f2826b04e6178412345e583362eca2f1c5bd178517862f185e1147e2e042eb8b828bc7291c2f185e1147e2e0c2ea8b808bc7290c5c18063170117865c0805f1705177e69f80071a8117766be80051afd14b65258d8b06223632276c4ed147e394420a8e4e89db393c2088e5089bf13b426f8a4d1d82266476144ed94823b042768ec289bf3b0426f8ec2889f113c77585311dd1113e526844f1dd614b4774444f889e294a2edcf0b043e3c32176cf1300123c52175c2cf17d60bb42de825f178d0b3e17585db03360b3a2edc5bd1789066e5d68a3d01262eba0cbcc6d033631b40cb8a450e0231ba0cdca4118de066c52845d99ae20b9c6b745cf811628f22e5ca4b07f2075440b88de8b87290c27c85bf073217060b181e903c516fe52181ed00a2077a2decbbd014a2efa2ddcdbd1ba2374c6e18dc51b6e2b446d645b983ea08540f9459d94a621fc2ce45b7949216dc59188aa8b6f228c5244189948615c40c487428b670dac1b481f28b63026c0f945ad94a60afc15e8a4d1492277444389c48b57294c4e18b2313950aa652884f7055114b629685a98a6229321abca47067e07cc02983568b4f0f3c06783d48b4b0b8c24145a380b20d3a0b9c1730e0229122d0c883149514c64f0853114a5167e105820d03a1166e19c823f149a11ac23180df0b3516764ee892d1399166e05381f289ab13542708a5c8b331ec43db8a3d1482011c07d406194820634520815503d2072202fc06100be290a2cbca4d09ba109c2314595892a125c0f9443b887a10ec0e8459389ae138c52e459194921fdc479887f0b1f27742c3431194a2206c1888a468b1b28fc34d817f0d2d162e19f83328b0f22945244585929a29322c1c8e51495160612681f28aff1ef451e83fd0af7024407c45799d4a25ec753457791a623640fa45759496239c58088e889bf137c528442d82ae10b22b9c311099515c639f8a428abb293424b815708cd156e52884cd159e131a064ca4d092e055c234409f947e027c064811e8ab30b6c24a848d1546121a0c2c217092e055c10181848aaf243c48b8a5e80c301842ec8a468a9f292c50988950ca2237a257c7690ede297a0edca43148e12bc27f8471069e076c066808903e50fe644a83f88a97204c0ea453b9496224c29d45459de21554779453b90262382227cee91dd6113c4f28a488a2313dc288452589ee132a290c8cd119607d228fcaa103c10d4e1a98a468a2f32a465e451399de093c678451185c60d6a090c121147d143e52286f70f4d14364568a488a1713e427e4297947e0a5c09145018dfa1b6436844fd898a2942278ced504363b5a1f2ce1307ca385225fc123147d047651f8a87023912de4e38b11139912d66f38dfa8433397410c8e5e89533bd425444af948e13fc1a9421d843a3bfa254c21d1df911e623c8a48882324842088a46878b1bd437583c4894f27c44f68a5e89332adc2914481941e27c43e88a2488fb1dc4368447987622b0c1d944758dee1f1c3a6874688e3290c27f81de88a71d343a88a5e88a33a9424c8ea6889f3ba429f8eea889b216c5798858843b3be410e8efa88971df43bd81d48893292c407840a83cb079452144479232238a222c73f160e1d02221c85f10c2297a220c9ef13e6297a21fc80110a110b62338ac308d110ae1078a5284ab33bc12a8cf0883705b427c81e688331224564848a8817292c445891311d10fee3e587a087f3224c0ea4357948e0d5c563835286af0d5c52343f7843a15720afc15f0dc629321fac41d0995) (ReplayFast.packedGroup 6 0x65e0cb8c9a8d1b320464d4623832e32522f6cc811929178627686ab1d2d13b627685e10d5239ca276c4ed1d0517862ed83270d4e391a2edc52d0d4a38c2296c52d0d46386a296c52d0d3e3812296c52d0d3a37c2296c3250d363782192c2f90d32372a17cc2cd0d2e36d2166c52d059a0be41928d628a5b14b46cf42cd8b720b3434a8d228b7316bc3498d0c8b5f15b43488cf68adb14243478ce08a1314243468ccc8a130bfc2f08cbe85ff0bdc17f8caa85ef065c17b8c96832f0bbc0cb8c828603068c522818d035216bc5204035801e00340fc8059060200d21b4c36b10d221bc1b485b88a031d6410185ec89e3291438287cb0c8e1e7223ec7031262084c37586db08f9137e10989370ef61402168c7db0c4506c628481b0850715b41684247848e303414185db18490bbe12382ef09e2303a227c4df089d1abe357844e8de33a8c75946ef9d423aca376cea31d611ba67508eb08dc739e474746dd9cf23a32368ce3b06551b3e7088e268d9b383c71346cb9c223892364ce0f1c491b1e6f38dfc8d8b36fc6ea46c39b823752360cdc11bad1afe18f8da884b3345c12c46bd9a32096235dcceb1a011ae66768d028d6f331466b400b801632da35ac00b1969091e35a824717c51ad65ef8bf885db3c0c17643239e020bb217ecf031e0d0bd67808f0684d709ac64f42b584d63272005c26b00163282139c2b5190909ae35a82f506460bf4139826b18991ad615a8c888d670ad464342ed9e0a0bb210ecef70439113e772844e8bf33b842fc44df9d7e137a357cebd09bd16f675d85bc8d5b3ae42de46ab9cfe13b63548e6e8657393419543299c960ca210cce49043213b472b421984323992354c6a70d52390c2768e528d53086473046a79c5a1a9670b86a39c021a7e6f6869d9bba1a6e6e386999b621a5e2968d9a863f35ac18f431d9ad20c7217dcd6705f517766b282fa8bb3358417c452d864a14b42ee8d5f0bb235ca2eec5dd1b0114b62968d8e84b334b412c42f19a520bc2172cd2705c917ae69282e48bbf348416643258d2a0c942ef8d1f0bd634d22efc5df1a851a56684869399e61a4666e868f99921a3665d85e1994e0bfe64982f7832e31fa177cc230505065e2ed819705fe0bdc6228c2105dd065e0cb8c708bb7302c278cbdf17e9066e5b9819a865b2dc40cd42ed865a0bb42ed8f1085db0bb478c432d865a13c42ed8f0e89e30bb478b44df89e23b4c26f8ec889e313c476e45bd8b7a3b4426f8ec68b7b13c476d432b865613b472d432b843239a2194c32909da3962194c2191ccd0c9e19384ed1ca90c9e10c8e62863f0c7c19385d91af50c9e2ee8d88863f14b46cb431d863a0c7c2ec8d78863f17746c3431d8a5a365217dc2fb063a17646bb431d8bba361217dc52d1b250be617c82fb0bb235d217dc5dd1b050be62968d9084b3096417c85eb1a790be62ef8d4a85e30cac17885eb1a750bc62ef8d4885cb0ca417285eb1a710b962ef8d46859b0c9c16685eb1a6d0b362ef8d44856b0ad418f827318920bea15ac19718e90a0e141831d05f20bc46234283832e31ca0cdc2e50b7a066c1668283056a1782344c04914791a1e76584fb1d991a1649b86db0eee0a9a20ace411c7e105471f83ff1c8110561588a488823104420a8a3e8bff000440b88030fd117ee0fd85ff0bf5181e0fd86070bf5175e52287cb0bad1a0e5228a130bad10b6526849708590ade00082bf08420ada240c9f513ee0efa004c00909010c2e181830b054a291a340ca5313be24d44e242cf859e294233fc3d515920f5a134c6510ee609a2037c06f00f60f4a0e3c3d915120f4a0e2ca41038a2a640e3411d823a04821e2c93d078911362268a4688eb11d452140b9842a02e233ec7431485148e2918a528cf71d1452146798e8e290a33bc72314810eb61d68a488ceb00043f4421b843626e2339c94f149915f64288a46843f087c2be467181fa28f2337c7a3148919b63cf8a448cd7229c5244395922e0e52334c001056d187e0528a3b0c3d199e4548a4887130e24523466590b6291a331c859148d19864298a468cbf2154523465d91d2292a32dc8e1149519664718a4a88c7118c52643ab875629221d7c3af14910ec61d88a48876b0ed452443b38766292207bc0f7147904060808a3c81f303e451e40fb81f628f207fc0ff1479195e0fc803483c30784521446b88d62932230c4611499119e2338a4c88cb1194526446988d229320eec1dd1485072e0e58a408c9f07145204079800601e20e0c1c1148119360e38a408393072452044cd899a2942263c4c714a1132e2658a508993132452842a784261b42003c007054d190646f8a4a899f133c528463f92a6293231ec721148118ee38d8a408c7325545264637843e28721acc359148d0d3e1a78a468c6b272c52946339386294a318c7a5148918be4a58a4c8c5b2734529462b9392294a314c9c514a5046e08d8a3e8233046451f46278d3a28fa312c1fb0bf5188634b8a3e8c371a7c51f46178d3228fa30ac7a71489162634d8a3e893f1e84522449b8f3a2912179c0090b110ba624d849f14b909ce17982e9184e30a460f8c1d17e628f40978a3f180e30345fb827317b62f742fbc64f14950ba61748c070bee28f45f98bf704e62f6c0608bdc8a43384c2908e148c2729143cf8b0b0f45070e0e18a408c23))) (q (q (ReplayFast.packedGroup 6 0x1e4c34d46938d0e066c349456d8d0e066c2b6432583361a1c3c983251bbd22e60cd86870c4516e6343819b0b7122c60cd86870b5e342a457c68703360bfa17bc68703360bda177c68703360bba123c6870336091a172c6890f260cb420a82e48a131a1c0cd850919c91ade00586b68d5f0cb4357444f865a113a2dec32d0b791ab619686ac8dc71a2437146dd8d121b72194c41506510cae20a8e3d065522b63448e7491571a2473b48a9947a04a40208100914f292c32288950c81178e2f18a44914b132c55684ce9147144c67e48a181fe29c433847b390061eca448c66b1626199a0f2c885110e07520eec1dd1556079238eca41008e09fc38e43699b860da46e2487799de098c67843eb87ce0fac52e48739492024429e83aa8fc329246f583e50fc121c62a8816d049121ae7568eaf0af23a4c74c48679d4a20b4753486383361a1c17b851705fe180c648485b898e2b742644859922623aa42bc33f05b20d622c3c0910126161a42ac81510a723cc32d4851947a03ec53f80fe909b2944272818d099521260ad8848853728f402383fd0535212e0b681e29093011c27581cc908f291c1b18dd0908b1a2420a8e7d149a36bc5238da31b6e374c6f28df71c16388471b83291cee3a243fa8e851cea08647198e1d1c0e37cc6f1884386c637323fac32d1d3e1fd4378844f0d5a20f610e85f9095220fa35ac0911479002e34386b51086323c420883d0015210e15a800a90831f4c63d468994a239ac21a8e6c8d0f31040878c42865b1a1c528419b83361a24196483f9e120bb241ec27304d520ee3018c7c90730b8c419c4f7090520c6520803909ba20be0ad81c2905b26344c581f48eef11e43bb81f28c5f18bc526482785b60f7c0e34823983e04bc60e48219232291a324c6450c92075240ec059103700e432b48118c4e05dc310480b89f21342404c2df0cd11ffe01e8656888b111452147fd8b2a10623c7c48309160b6c05581f28e97378c6fc8e0b0f1d134e2698a5c89271d2c0fa40e781ce124a3fcce9f0de21e343facead08a11fae3f586748fd3328c0fe8ca48fcf058c24b84188fcb180c64885ec8fc714dc10f47e19be61f7e7038e1c848f2fcc12347dd811a1c623edc32d0092066a3eccdcd0faf36846db476599461d9465247d59d4a26347534479949202341f184788fa7328c0f88ca48f9f384c1f68e148f8b29040f987190082072a3e1c55105c60f3c56a83da8f83121c563848a8f7f3a1474c47bd825228fa2bbce130aee38523dcc15b08d11ece3f686748f5f025c05c465f948e197c58b83508f4f01440ee478b9d2611443748e9d1d5a1e32249c4930f151e961b380fa8da71b4c153478f8d9e1bec3688e370dba0ca43c747a38ba628fa3d0cc1f183a1e7e09e813f03e51e7615381d48f33382c71047979c4238da3c9cd5b055e35723c7c6e91cee1e347448e9d1d5905be0b781f28f1b1abc356821d0bf20bd425483228f17124452e4789999e338a300c60114a11e1e302862489e71244279848a8ab7294426e855a8b53187431245418a8216a231cc827105e18e23aec86d10d6297a283ca4d0c321d72165c3890a0d0abe15782cb14911e16272804706611dfe0ea8767024518be36f898d0c5d1de63d886f70f5106860d08a5e8e8314a43a041cb9482193c54d81ca8eef292416383df07691dbe383819509351dae24d8b090cdd1da652084e502b61da40cc81c28ed32904272815b057e198c0e147678e0a1c0c0ea47638c02290c38384c68cc706440e844238dfe1bf40ea4421884610840e8450782da154430786630cbe0b9c28384828ebf0ccc56083368df3292430289eb14921fdc37c475d949a18e431f87f50dbe07d23adc7ef0ce91d5e0d1818d14821ec40b986148eab1fb42ff473f925e1cfa298c5310a5218aa30cc97712f207d22fdc6190bf51d2621a841d085e29343a3c9df0c51145628a87408e8b08d4148866e8e8729040f680450389147e521851f03bd14be29787418a6218a239fc7f10bfd18062638aab099d15ee2138600853728f413f857a851b0a3414d8a5c8e730af4334473385c219a2398c20f14a51cb6112822303a11cae51e827f010a03e2392c03d0a7d1c8e16086688e4308d4148849a8e3f1f243d5866e887307a40f68398851709e4145866e886f10e421b81d08e3b2904275815b0e37070455381c28e3307a40f681f28e2702441d6453f859213ac19845318a6214fc5264711948209fc0a781c28e1f00ec0d386568e1b190c312470b926a24dc0ea4709926a200433a43ff91f20ffc524470191f223cc51e84e5008e0cca37dce211c460f947038de91be51be652488f30b0d1bd652286f70f6218c2379ca450e0a194c24d46ab89b6294420e82a88a87124c2a1848c8d53136c18184ca85f715440b5848285cb1a4435d8cfb0d2e096468782e50bb21afc67382fb1b461a643628cfd0bbe373c34e84b51a26378c6fa82f1063a36946dd8dd11bca37dc3658e0d0da2388436e8e370dd20ca43578e77043a3a2417e8e9d05da3ab425486ad0bf11a9e04686708d4b3a0474d43279ce2391419346a39bde382234fcdef1c051a766e48dde8d370b346d946999b3a36ca2efcd9d1b710bee2ef82fa8bb3177c2ec469799ea342a34accf51a211a4e2848cde8d23332c66f468f9996339217fc2ff1979) (ReplayFast.packedGroup 6 0x11c2f2463f949a19cc58a863e8c8f190c32381d483d707bc0f58a5c82bb057428282e315b212124e0cc7d0d1a29046568caf0fa6323c2f649bf94920ac433349bd9306018e70e8e1f0be637fc34f405f80c6017c51f49bb86ee292443f8a4a9373292c44589150c8126de677826119e10ece52483b3150a0ed24acc41112b11ae635c8cdb19cd1b8e1bb860a837323cc43f88ea834306e40d046dd818219b2368c6d10dc50cae19586e28bd70cac36e45dd8bd6177215ac2b5196122ae1358cb28dc722ac37145db91563a2a193c2191c3238d218fc3270f26066c34385da863b0c743c9831f1b55253618e8da6915b0c746d24219843222b2194ce3906510a161428a3c8c33052430c436582820d92499cb1112651ebe00e87ae920718440e8857b0e4516a643a86050b511aa63548a508e27292429e871283af1504481408383ae020a447c5411299212652987750d011e363c68a4a903b09fc424480d817a20723d9c80d0f65215642a8a4a8ec71d8c528471f8e3e2912384c88f0e1121f63b986050e19202652989dd125a27123aac87d0ea91c3e184870e861b0c344044739860e10c439c49b5911a16a24d9c8690b6621bc10b48f7912623da448c891149107760ee8a42914b2294528476b8ed62912066c0cd01be1212153c7710dae1bf4153473f90fa1cfa355c6ab14a10ace15782b28d1b1acc34646a78d4e28f24d8c56914a126be51f8097023d26b64fa862c9357278c3154433886210cc0e849a78eea18a24d0c9dd14a5267e26d84c6901310c4404499d9c6e0ca236fc5d30ae1186652686190dbe19ca4ccc6db054d265e3a7867a8183030451e4993947e047c53c812093231b4436e45d585ee22bc28b87d3191d018e03185d51485263651f811f14f612fa4c3ca3d0116097a4c2ce1d130722b47198218921b24345254981930e3a9a257cca3095e32921e4c3c91bfd124e3a7849292ff007400d80150b021eba4bec01d00361e8451e486b949a39ec7428e9f0de21abc10e883f095217e443586ac92f7382c3cbc797065104ce0998125023d25e66e18ad11b890f0e1e18dfe92eb220c4ba497781b225d61b98a48902b294427289748a9720542a54975899621343838a428acf159c5228a17149525ce51f89190c4125c60978a3c9143125c0b287c08f0f228451e436586ca1e1a423cce319f10bbe51e8bf305dd16ee2dd88468b831704521496f923228fa4b6c04103da07323d7c3670f5d1606125858092d728f4023827f01ed25a651e80bf06fd034624180d10915259e444888d03a9255e01d833089b3291450981d50896194424d42e9825604b41748366835f292c32589568107020c01381ae89a713642694959948e0c0c140453b949623cc43f88550a7607524abca4b111624543054353948e057c56283528e470b741b8872290a7292c43f885292ab10c439949539a0e09c468243fb87f629124a8c335157e0cca025c4db0b1500fe01f804b01ed253e05d80bd03a125364f18902929717c42fa81f292930ffc2c1494791563a224a2c2e3038d250e051891a928329040c8890092731ed44c986369267292c29d865b102a112a2c8c0910b2124ae16181f292532afc1d846a989fe1aa2493c4f90905249627c848a9247194c32881d492432924163890a923b0464547811a88e32914329847092370f5456283d2921b205c3c6490b94920ed454083ae920729241fe8091076111c609d8137120629120edca4303b6291c521805509fe0d4c02784709213014c08e4093812628f2480ca4109ca2402483c82d000607ca481c7b1084619b246dc8db1485240602381c28b170c0c2c548ff80862142478c0a7090d201652682c90b351ef640286748b97292c15289131032172a32ac6550f7a23c247bc93511ed23f652181e114f2078a0edc05d03b523e61fe878491ef204c3ad48f1947a010c1fe80fe91d30ff446348e782e6132a472ca450eea1ec430948e38dee0fea470c04303e5237e32a87bd0201236e02888d78532090a46ac64b147d234649689f5139d1ef632587bd14791ede3d887b70c9d233e32983f88bef233401785a703e5030606085f7147d19166d68a471b9a373c2f38d990d3116a632285a8919b28fc0938099023d01ce07c807301f5080e6518ca50406081c0f948cb881e232605183ce870f277c1c382c91499231e16484db066102760e1809d0c9d23162e98588918704ac0968a5c8e730dc4170873887e31f2c3bc406380c60fc452348c1949a136c14a42ef848e0bbc4118c0690e70cbc56683368fb729243ed83aa8ff3292404888730a7a1f6e56983ac8f1b246432586408e970474428868987fe104432e43fb8c960fea311ca4302c607a40f04217842e07d2196c623065a1fe2311ca4d065a3a7c378886b0f190bfe3438c8f147a1f6c5f986231486145c41d82fe882b0cb420a86891ba637946e6874a84e71a1c6488a43148231f43e98273193232b23c5c32d0f15178620a868903361e4c34385e08da3105436843278d12105419344ed8d0e1a2420a819b0f2613b474d4219882a0862359c6870d6517663c985d8859b1a1c3c9819b059a36e22eec7930bb916be343819b0b5e344218ec79306391afe3c986be856b1a1c15a48bb8d0e09ca0cbc19b0d0e065a135c68704d50be6343879303360be234dc19b0d0e)) (q (ReplayFast.packedGroup 6 0x2acc12444ab89563a9a568c51719a11b7e3e586de959f145c34843d987320f6210bce131c2a1f3c10b4acd8d3226cc34e4ac99b4636da10bc8d9042d2b1e3488a60958b381c561cdcd157f2a646f9484390862a6255ecca3194a080c10a8260882b36dc20a4abb807a070a2d8ce0713090f661ec83d505ae16c255ccd0f0bb92ade28b8cd119c50116022836106692ad64ce8ab18dd2251c74e8ead155b1ab441e4609814618222dcc53914b912b62dc85d8895712ac25681f295573a944168ea6954f08d455980a30491280e5018a428bf337d470380630bf23872321c057017a1c3a2fdc6430bf500d601d80349547028c48e4aa180be041254fc097067d127e3e585e3161a127a536c69b06c61a72527c6990d3901360268a4c934f247451f475994a6278c4d3434d869a1d6212eccef04ba33c2316c9ed0c591fee229867a8fd7370c3ae8dc48b8b1fec3f5446788ce29321b7c287148607d42e2836e91d7323c4758a428fb336bc5238d9906c61f62475c8b911d5048e2e881228b7b16f441e4a0f8f9e07cc1f4ce1307d23852475c51710761682421cdaf148e368c6db88428eb3155c47542618eb21d840fa417999de0984678417782ee05e433e4869842a07d2026c15b0ba900de01b804c907f1a6c34e478b90d207d22fcc3e51bd112a62fc84a88bab15044ee84628a8b151441f432d8a8a176c196878b141d0bfe5368a4f05fd16865368a4f0ba9066e2d08a6d149e066a18fc5a1149e29b418f486b8a8a21aa54ec54506591fd62a287f4882b16842a28414908b15142d0884490c729b45278862915715143c545e194da293c2d088ab0bc113b62d08a6d149e22ac276469d8b421a72166ca6d149e22ac16645af949e29b42d746c78b421b1a25ac5a10969065e527819685f3293c53682f88d37293c536869a8d27293c53686928adb293c536856c9173293c45c45b9949e29b42dc48b1949e29b445848af949e29b445742f7949e0bda123ca4f048d0b962a285a105c9145e53685168a1329b452785088d6f29b435b400b94da002c6628cd8843b151410e44a98a8a12a254cc5a11bc52a5e5368cc2952b29b46604a938b423792548c5410a5618a2026c04d0cad148e5298abb0a452a3e10882210c252a361478131135d0c9653685a1149e0be434e8741064920f62a2844f107920b6252821510592a2e2a08a870fb52a261cc8a48950f27740488a48950b15444f246958d2a1772541c9190ae92a06520804702a129fe06a83aa94fb294c4ef89a694f7104448a83d0866f07cc19f82b9066d0546520815114f313ac0e149cd8c562cb44e64a77947e24644624a7581c202b40f947f78fee27f2539c4eb065d29be529887f13551d066d689791b5d17a667485e884c714a452985410e822cbc315426184c609840f94a6d842232e2535ca5109ca1802451ccdb19ce228a534c2bf08cf11ac54f84668b1701142c54a67928e3a72532c81710320752531c34d0a19255e1fe895694bf0ff452f46638332198a530c6970bb1012e0f980430095297e021833a94b70f5c54683d894b3331c2898ccf108d1fe61fe87f894af293c51f8c0910460bda33ac1d512ce19d252ac1e514910bbe1778a4f97b62f740604a3b99a2338c5084a39915a36ea3dcca4d09ba1ee251bc7710ee607524feca4911e61432264c4e509910b4616889fc8ff3292416487f8946b29341628267153e11aa10bc3e911a6085a464c5511191232e1718551119528ce52287750c2516ce6e185b31b8928c605183ce945f177467c8d0e9367370c4d98dc4945b03041ff82ac94570dc40e843cf879e2b4c1e84793947a214408083ff0b0d1a1e1cc882707aa02640f9452d82a2118a10cc3ad00ee0ed20cdc8ab04321a1c3c9819b0a5a38d22eec8ab0bb90c7e455831e8bb322ac2ec42f191560bc235ec8ab0d790966455825885f322ac17c469b91561a6a192c8ab06490b9645582e48f4b28f404e87a49453154404d83d2842f085c0f94a2789b629423eec3fd1491149e1da83b105861f7210fc527043d0dde1bb88831491289652287030bad288e528842f099506be0d78a4a9443294420e8a1f89ba132a50ec16d091d16ee6de85ba8747294c43f83a29437294c509888b0c6528665268159092e11a241fcdf31c1a1b3c4c886e90d5e087441f84a90bf21ab47568e9d128e267471086fb142b17cc6ff44a5894612940f94435886a29424cbc3ff07fa196c43f8a488b93290c2e489968edb328c3b68ca485ff334417f41899486174c3e5818890df370c4378dc49423144c67c4a0f9cf63a123b1ca510dee279c3b14907894a241a506c8190ba215f22baca4b11e6203c2ba4a078cee2bb431e4a058f5a1eec52f4a038b921d3c33e4a0187fe23cc3c249ff9496284c09c81370ca6172a1f8ca130eea0fc2483c4a3120d27ee41984f713ef025424649eb814e11aa4bfc08b12fd279e2728a4093cb05b449341af942606ba4f0c097131923c60b288f082bf291c1ac8a7b02bd276e3d587c70c61275651e8127130d273e28283be939b294c4dd8632915734741428d1a84d722ac13589cb193109ae1358cb09397328c6528c911562323a2d0cddb1bb20ddc2d08a4893931c2c3ce49c7812209fc4e2cab304810b5616a86689387136c15f8330877f15241df480d83322032339ca3d07fa) (ReplayFast.packedGroup 6 0x7b402a851e89d313a43f14b6d841229125b4ca3d012209fc3394b63855a19745acc817124515b65f98a3d147e3024411856c9677331c66d8513158d1af674986bc89a3198c27284d085af0c0c16b4a1d8b2a0b64246493388462cda16bc2d7147e017414c8b3f14791c860ac849708c91aa652989dd16d90b5e5b4841d05ae2da40b986a885af0b5c5b4841c85af28f4525864b16d22d8c5ac84ff05ae136c201836106ba160450e8595013621c4108872085af183c525864b041e294c43f8b6916c62d6427f88f30c162a0c4998411166a136c16b8b3b114a17543418159046a07cc2c0809b10e12db638586288c37294c1be861a93d727ac2314ae390ea2b8a0eec0bd0cad05860b081dc96d7112c3144b69949a083c52989dd16c62da421a8a4b10fe08443144b69841e29345298b630422292c43f88090c1d0b5e1ae82d696cf20340e84b6590ea2d4231bc7bb0c6d2d8e5258a13041e294a5b0c7b10dc218f2541ca8314950b5e16b835882cf0a640b347e58fca0bba502c285138919de502867696bf0b640f94b5986062d621d1ca530eea284c1d14b59841e2d6421a841d14a6292c509887f149a2774108862896bb294c3ba8b5b93c62cd25acc21116b2292c27f860f041e294c43f8809149a2b0415f820d1672132a57ecad90a8928762a88a1c8c3727d42d546178c362bf430b4a1d85c628725acc20f14a6284c525492582da2492482cb3903a2016c1f741f783ee07ca06ac0d516b118de482863696b3032c24249ab94a61dd44d54a09831a28824f0c4b50b7636dc4f046379412276431b4b57814e09025aac23513192b9648c8a6501b11d5e0d18ae50ead2d4e14c83ee943f063450f4b5194962454325860a969f11542464b39834e2ce25a6c095015623f25a5c7e510822b725a4ca3f00ba0a6459f4b479d6a1ab25a2c163124907760fb81dc930326047524101811604025a1c05f06a513260c684c887070a1407c428385060e0a5a0c7b1146e19b2423cccf108e2ae211cc4e504711f963468add0fca2a524f0cad90de1034e06580d306b51b9e51f812713c11b4e37386d2967f28fc2078aa2967b05cc27e429f92220a7a59dc05506c20d4a59cc19f03a12cde3ba87b10db9285e50b8a4a8f6724ec3d94b358c562cbc31449af947e049c4d746dd8cda2bf4318427184e21b72589ccf905e12ac64568b1285db381c6d182ec94df294c5098a6e89f713ec5284a57947a2fcc52b47c5802e005400c87c490df3744363436b9cf61b244c88a4d1b4216ec6db86f1152e2b647058dc31b8a21bc710836b133a2aac5584b338d322a643784b318bce3662595c4250ab52ca6520827f12012b965808630866b051c2bb4305860a0cd2378ce7b152e382c36689910de125ce5238daf06c62b92026c9dd009920be13f882e8f471e8c4b942ed9b6e2b0a10ec21d05d9048604c81208b5f336c2d744c78cc6131a591ce1d065109461288006964325346dd4b1f9c3e0ca210fc289043d1e763b3879c963b1b6c31f4b1b813a07ca191c0c10c96275451f42f585ea0c8a0bbc17703e92c6602f867a962f091c2f64b139b762c0e6e88a9695c72b8c52549bd8d4626f2469c8d3038d2b8e48985748d1f331c667868f15c508f6520827f047a240256dce0d1c410c9e351869f1c3a0c9c1948b029327028c4c94205994608146524aad8426248a42cc65110b115b6663856d0a262982549c097134d241e75289071d4d0986651826119491bc66f98ada8d7b176c4358e9d08a23ab43788aac8a4f29241fe8526863b1af418e425984b20c7235fc6bd0d7d0bf612c86be843b087417e42f5843a0bd2363ca930d8d2c465498df8952f2a4c6fb42b5856a2a5a135c26b152d0bc668a82f0952b32bc54a42e58d6e0b9207ec28501f918363068a488fe71fcc524449f893e29124e6c9cd14a50fc632583f08c33052c30c4959923225621b2c13706c91ebe00d87ae8a2b10d428a4035817a00d22fcc5f90fc129d603e8a748d27010409481ed00a201e22ecc6930bb12c364c8884490b323cc42c4909947e04a44844b09846a0462169c2d30cd109e614282790cd922c645885d895b738847038ada960f023c05c44ab89563a9255ac9911c422ad2582c2350526126a34accf90d291e5e7068796951b2a3451f4a7199b628ea2eec171154d16be2d785dc941b145c347469792262832349c6930a261a5a326c7df065107260e48a710c9909ce1398a949383270454a4a999b9e2a62581ce850bb61fd257fc62f06f52bee11a863095f30d9c4c948ab928e22aa077c10d01de297255fc3e314510cb64ce898306560cb24fec5590f891f663ec8abe91a70b6c0f947f38fe6234c4fe4a9b949a11ac54d84648c1b183446c889095ef278c5294aed95da176248ec91d147d2a8e5518a3e923b028c14c891c866b00f419a4af59b5a36da579ce0b13061b3c37d8e8513222bc64ce89470fe92bbe2ed8e9c95db2b3c34b4aeb9b32291c6d78363149d1e2e6e18dc510de1e2a574c2e7079d2b9e63e8a41148632443e98ad48c8b2a644bc864495cb36dc56c4ae38a2633e220aca471b5a179c20a4a799482011c53c4ae19a260bc256fcea5094a3a9a56eccad15292b6e4ce8e1d128e260c4354ad99b9a2a6256bca4b11e6248c156403f807e07ca56ac5ed0a2d0c461888a4a95a7)))) (q (q (ReplayFast.packedGroup 6 0x13e43f38a3f0ab22d141b38beb80a20412298c5550a61106e26e87e880f307b402881290082106c03c4be994a621fc3544be789ca011c2f847fd883a1ff25f1c66b012603e242bc85703e52c3e66d8a3a86d31c441b445cb8b96284c1048a448b972f8c09c81370b9527d64fa89ad161e18ca5f2c4fb0af92f8e3298b6c97c337cc4f04bcb87ca3872583c09b160d107e526841f01c50f6e171840f07b5038e52681f30b2a2f2a06dc0db01c60eb25dac37917692f7e52084230c752f7652884f9085e13324d2c2d714810e8652185d313520e82004c9a5001106e648c81b883cf0a6402e81e697b7293426e842c970f28f41b38b8703e52f665228a4b14261e3448fca2507f1002648f80089097290c27c884a97430c24392475987f2294a0abca4102ae07a40e441e594a607943ac4aaf85c60bea405c18d101523ae17788ea90c7218c2d08a4087a30b8c1e84a89803600544dd887f1512246a538ca3d129e2752390ca4d14322b04390418f8c2619b43378a43046a01741218173031e290234bc697148d26fe4df82af066127e6520803d0139220e4a78a3c856b0ad4651826b117631f463d8aaf194915ae5298a451496284c2b545538aa627e21c0ca491496220c1c0427b84f62922482c905148521ee1078a5290b321ec42c48af915e29c25ccc8af17412de65bc8a5096c72d8c5254b7d9496284c4294b6596fa29425a9cb531485015602a8a42943f2e6451f492f943e29423adc92f0eb51ef649787bc941313e45044b37966e2912390c721149905860b08a42964f2d9452544c9841e294a200c4c914a108e61818238843f100410f499b844a294a3fbc22314a518d63fb8a4889d3294c31a8b270c5112de25b8a528133023404c4289851213a231bc99b0c6d185e30b8a3e84e3285c13846dd8dba29123d9c8850f652036187880c82df05bc7094baf975e2d2a047c08f075d26b64d68a5297af006400a81f68e23007c00d81f687a315441e84483808e1c42063ca4905860f7c1d940b7816e031c24146098c1228fa455ca4d1cfa22aa4c9c993147d2f562a8855897a70b6c1b348d5853223543a249db93b629121a7c2db02ca0d9a019c35900660d3a554ca4d02b613ac14a44fd94a213f455484ce8e371c6c5204507949a24b44ef850697a3136c11f4bcf89b622922c7c2af057a163c524450b94a218a421a850a95ab0abc2c348eb91d62b525b5c49305452d065b58a52966b2cd452946018622289c3004a6b862229aa552ca450dcb108c5a046d58f62030451945bd8dca1b543ce4489891a2a9424440759d5e16f2036c07500da09225e6c07d00e209225e5c2c7153505be70a87cf02dd2f260c68a40978f1dd44ef86348e27292416487128db32934046859508cd18f636c84df0e4e18f25e2c1270d4d0c3615e830c978713944a84ab5892a038473d8e1315692f060f1803104852efe1b3825711851a86525864b123203621d8c3e307610b860b88242856f0b8415b462181820a6a097c621025e1a825dec4110c152d2e5a589c097772914509877508e22d025dcc70b14a52ede4ee8b76887b29440cf843d059d2ed652884db084a18025d9c4cf114a2ec650b8a4493c3383436789910dd21abc10e84a90d5a3ab474e8947133a1afe1f28e2085e3002c66d8cd514761ae445182f115721afc4568da10d8a27825d7cadd0c0627025d6c1950e0e291256acc8f1486290463d860315a927de4fb8482900f13bc27a88c28f7b1fbc3de43d385ce201c1e94bab8776384a5d4ca3f025a102408f4ba787de078c018878e943b28740f942d585c627ea15cc2b905a92e9652681f3058a0fca5d1ca450eea1bd2021ca3d008604a407d4ba194e22ae21eac41112260f525a2c1f30b2a2d1221fc913087d2e7e70f8982973b292c532878c97370ffc1564b9985321b9a5cbc03703e52e5651e83fd007617925c9ca3f129e074402b8104925707cc19f82d902bd162e2728015002e162a1dac3ff14920e641d783b50b9e24aa5c2ca45170a175a5c8ca43031a13e441385bf171f290c38c81f302c623f25c6c3670b312e2e525891909892e261be81d507f217fa5c3c08d0f0d2d9e3088b66970b1c1c2654b83949a1374296c52d1499048651f81270241086610c859a9703292c48c88a716fd1dbe0c6876f1485287e27f8a1e91a3277c46847af8f5e094c12d8a5c91a3222c4684b7f948a1d9c2eb4a639486063427f805484f709ec5314b7989fe2de25bec4f91099165e526815b0b2d06e640781b882cf290c27f805d02cd2dee14287b10ce62902274c40109d124a603b806d07a90ebe5248929075d2d2e3598a43192232645a54265850a0844132866c838f0dc417081c681330f8c04c812701710a0602f85d305012de616b8a1f14810ede16483b695cb2b945254a7185de1acc64c8add14e12a161708431150919de75686ad0ced2dde5298a1310fe18a2571cae3149522c666d88b0839307245204927947e302441188b8907b292c5098ad68fd3294420e84f9099919de227883d0952285c17a445394821bdc22986768df3292444086f88eb7200c3ad4203885e249a0fbcca3194a080c520860314861fa40fb4b75815a02541244b7394a627d450d490b8732242a5b8c3d5082215f25b7c08901520922418c4110c1520be4178a408fc7290413f883080ab) (q (ReplayFast.packedGroup 6 0x2ce4097820b06f2192c2a8890512b208d4122876b1482139401e8623060a0cc419f8a89129100265238dad12320024113876b046a1f2466d8eb5004222544498423147a099435a803b07fa03e401283ee80432914509816f1bd636646828c91056a002c1778b4b19aa1ae417e8dad1b761b0425a8a4714923b7c319862914fa25244f689d714b22ae46d085bb1b6e0fbc4b0896300be008433088c70eba1bc46e18ad8844f08445228a1302de37ac6cc8d0519220ad40058a4305de2d2c66a86b905fa192c1da8ae1115a36ec36084b5123229241f28e291dbe290457384e5007a2c3c0e28ab9087236842dd8db7044e26ec53e894916761c9475a8b3284533a4c2a884f902da0dac0378a431d26167c17781f9041a2ce46ff820b06f2083c76f8a450c96284c6828895112608a443f806f148605b42a8815d05e108a61148ab919b608ba114c87f1bd636646828c91056a002c52182ef1696335435c82fd148a284c1da8ae1115a36846de86c1096a29241f284f91c5208a21b5c62914fa27745248deb07ca0dac55c8da11b7a1b0425a83af02ba0bc21d7ce2904510dae5a58cdb14b108be5a58a4514b228ec3728ae6845336b45238d991d6a0dac26d83f4844f08bc38d8229044e0eba117c22d045e0eba1dacc91056a2d2c66a88a285e30834037859f06c629241f28deb05de2d2c6ff8e2919220ad41058379041e3b7c522864b142634141088d990aa20b8c4828235048a1dac1e78a4115ce139401e8951068236bc75a82f084eb01bc521820f148a284c1088a8502de292439c416f90fe2022097ce29021601bc521820b041a0de41078a450c96284c1088d99111624542748a1b16e629f44ee85551d2629246f5812f06c605bc16f843113c905be682851319b6324415a8cc719a6339c67e8ae1115a002c35d82fd0d8612d452184f9041e3b7c106820b0422167c59c8905092208d4603876b048e290457389c11d6a282402a8a3b167639ec55c8da30bbe16ec56c8a971be6278455588bf102104be6cc8d050a262914509888b041e336c0378c91056a042c53e8cc719a6339c67e8ae1115a002c35d82fd148608445b9816d09f213a44ee8deb1492192c48a858307fe3a4c50d89f30aaa27444eb85411c52082c10683791dbe2acc5238dad1b763ad436084b5025e167c59c8491180e091c5a58a59157205bc6cc8da10b762a5c6db8c07048e3ad452184f91a0a09d42aa8235079a092213ac76b14822b9c4268a09167611bc73d86991d4a2a645f0416f93ca121420e82750ed608d4124884b178202ac0b7836b07920ed213ace7b1a0a336c60382471696296455c8d990a26324415a8cc719a6339c67e8ae1115a36842dd8a971b6e002c35d82fd1b761b0425a8a43148a290457384e516761d0c34c8a991be627844c08aab117e171c13a8616825f13e45248431057a120406183ad012228f2085c06f1486082c1068379156629143258a13042210d4496855116ca05b4520876b046a0924521816d09f22a1404d8b39174d01be105820d06f229143258a130422175c30986f70e0e0a1452084e5157604bc08581d1147a24040238785045a055432780b3016a252c2a8806f12d51686116822f0fb5042e0978211148a284c107820b041a13c45128abb0bae1bdc383864b0c260a146068c0f148213943e583791a0a00f40e1822d046228f463e8285148213944fc80111bfe38a41fc810b180e091c4e08d99198e22ec1358cd311462b844568c0700161ae417e897d0f9e139475a8edf17e625ac2d0813d0d1e29dc55c8a471b5e36841b185250b7625cc36286290d8e1bc44ee8dea825f08445228a13041e082c1068abb0bae1bdc383864b0c260a1452084e50f960de448a85cf122a291450985d70dee290427287070c961f2c0008b7f136a18740498a3d12d61e1409785ad0ba6149452345cf8b3e27e42e78a3d14e225ac09e8a770c4e291c45f85251435303e52285d70dee29043258613050a1c1c0ad8a79147930365208a4d02b629e451e4abb9c52291450982110bae1bdc52084e50c96184c14284f1144a0fe4383820b041a0de41ff82ad0b06291c48a8abb148e29042728eb507f2082c1068379041e291450982110a4a18a460789dd02b6292460681c2981f37fc52383631b5e31f445d826b00160fe476f8a45142634141088d990c5229f44ee8cc7149237ac66983e50d720bf417786c5138212d44518ae1115a36ec6e886f112e6368455c8cdb14b12aee5268abb099613da606c03d1205149621a85249817293415f859693f3290401e89f91296193a55dca4109ca15ec0ad8aba82170a1401e8a3d129e0774085825e8923290c0d3805716a510b627784910911038e21680e3003a2e1a602c0c10c811fe63fc8a4898071f2c11a82aa8907120c5204c019496041c56b4bff803a007c5238303067e0b6427b815e94ab28fc32589190b1921a643f8a4a8ceb294c4968a7c83b7150429e852b149221fc59a40f183b6291a075c0f101d61f6a312c76510d207da290c09301222954312443f887e291a08ac1d5100219d2079c521000605ba057c0af01e6045452e4bfd948206345944bfb949a0b1c24a846697df2fbc5294bf98e1629f25fbc37d16e52fd61b98628910b294c44286a897e3294c43c86a897df1c2c4ef84e881c710b40714bed883a) (ReplayFast.packedGroup 6 0xad45a589f514360c7457082091a09096664882b504e627d4682825914362b824e0c209148a270437b82ef0d6609ac6828bf313f208245228a13149527e659b89ed13f22ebc51249c1946a27041774a3598fa22ec13582091a0a27d412c8a1b15c1204635c8810944b096450d8ae094432b8412c48119022096250dccd511450bf617e826b0d660bba35dccdb0a261aea17ec20905f9284612386b285fb34144fc82fc901710bc4054a0999b6144c2e7415d82da0572503c2c5080527e666d800b0a261aea4fac00b19aa1ae24f6ca3f1812208c0cb410386ce040a4f3c41d05b112de2a0852b096d274616b8bc8939f07ac0e443a194861c0c1d045e38e06178a1d0ca430f960e824bdc4ef099d22ae73e86cb132225ec45549cd940e290226fc6eb09bd0f7e1ef8a488bc3055c1b343df87be2482276c4ed0bc23aaa4dcc6a300c511162228a4093171e145204291846a0a443b547a785ae292230bca4b1426185a0feca4303fa290c14c87a68803294427c84008373192c50981b8921729241b9890a8fc337fc3f0497394820b0c2728b1a8b4b0124023863a8a8f151c2d246158c622c0430a46199bd629243518bca8a0f29344ef892d0a0e07d458a86188cd32d3c33447619d4a3a9c4c584a3194632945eb853f155629043b087d3148519164b9864515b126d612683e3160d1d6e40788930eb525d64ba89ab9376294a34cc20f14a5140e11a86f70c61105e56c8a990e821a62179c4170a060bca389ca4907fa1c4a282ca4300ba1414392499f85be273a332c96112c61992435ce7b1d0a21ac50b8a9c92e314945db4957831a007c00d801709f22e3a4a8ca5307462cbc537494986fa294a499c165092e121a153ca4504520a9c46748eb886620e22daca41027604dc4ca85b517bd15a617a85690439158e60f8c1d12e10fce52682c909b610744f583f3067e297a2a6c29309ee105c2a6856290f3294c43c89aa91c7083c52948d79b5e291c1b186c4918b1f3c1f483568043251c010470d853a0bca2dbca490b6e199c157804c8b1f0afc2c78a4c87af1df4386437786ee21fc1eb83e31491229e522844b16fd21365218c8f0c061bc2408c8a315c11f464f38b848dbf1b7c52144ef89de13d452e455d949a10742ae47c99232229a327c4111232269a018c02d0062193a047c399011e07ca3d1c8eb0d211e4601981f285b30b6424a84888d87222c4dd88ca8d831b0436187411b751dde4628a3e8bdb0bbc2f642d382da0b4a3b6ca5109ca132a392ca4302da235a38dca11157108c6115823103851bc664c8adc820f041c2ba45bd827205040a2877b0b791b964718a448d7b24b45b9468f8612255a33eca490a1a0ac45f146778ca2194c5ac81148a3315544dd8519139919865e0878f03c5107e00e801f00322934294841e8b23024c2c8462789f613e452186f70cf9189637b870714422902311c1991441092611a82488a1f29143e5850e8c3b28d42c046179496248c15245cf99ce33f22ddc8eb158d16b61108a528b430f3c524459b93ba2a2a2c4c40707ba296a29fc76d0c49145e4d98ad88a03331c28984ac895f0af43c244a194960ff452483ff10fe160a223c44714a111de04d8a88888f13fc1818400884f08542c6833f16850fd65258a1313710b4e5218505048504fe09f80f685770aec16943cd8cb22c9432d42e194a6284c4458748839b266423e82e0811302240e643b59482056c53c43b18a8214ac59a413d827a023407b43af87fa011c29f436b86fa27d2182ca4b101e111a178c99f14a108e61818763148613fc11c8b3d14810ba611a829105321a0c51f42e5933a260c19586bc83130ba424e84a1118505de0c4817684eb0294051825d947e1f2c32587a2848b32946518cef19e209743c88500847f14a43bb422f949202341d8417b8b1a16240bd81f48453224c44a8a4508462eea113c51d17b907a60b2848a82170c0c0858a46825f24cc522406f80de2912085c3110f19030e40a8a4080df1d8c2eb40098422083c105820d15660de40378a43001229340618a491bd204bc714887f149a136c73e8c91056a290c2898a450c96284c6828d990ed60b5c11a87d10f92336c5238dad055a3ad41ff82ef169633540b68a0908a210740858c7b16720c042f682bf198e0ce411f8467199e165467181e90f9e23b447a8cdb1dbe274c257875d0a2e37141728e9308ee026c12441e9966a2a12097c71d1479042e27c841d1715030e06183fd1479030e085887f0012293416484db00de290c105820d06f229143258a13018615ec4ab8a3c8187082c1068379149a231c29e82c909b6083c5228211155223042cd8a41045a1dac16b8235148e28f4156803b113e074459a862b0aaa05b44f28bcd01860eda085c009149a0b2409784271182042c2d0412f8012293416484db041608341bc859f12ae28f2085c3fd147900f652084e503d20712010ce9d0dda19da004c10b00de324415a800b1486082c1068379041e3b7c5228a131a0a08446cc812f1bfe09d459c82ef1696335435c82fd076a2b8445682291b3234145228a130c9601bc52182750b3e0bbc1da8ae1115a083459c812f1bfe38a4085820b06f2083c108816f14920f94004812f04222914509820f02de292413a802105920bc2010c2750b3e01bc521805b09fe08445228a13041a))) (q (q (ReplayFast.packedGroup 6 0x159c32043eb844a088c0e8423f9482292426e8157047d0f9e5228a1317450f6e2b183248773368c2ef4377937218621b7c37514550d7e52884d512f50d4e21a82cf09f22942056c0ad16ad0cb63a38a5285ff1fbc384429d82e606a45208bad148505de51f85d302ee1dda14aca41031a13943a1428f9d4a262475342659bfe17e212ac78b06c6291a08dc86f02361b1a129c2ef109a31f2120c2e30aa2103c5184153949a07442108153052908163018b17159d06ce05183da8363323c40841359d26278458341318a7e2b3a08fcb0314be046e3a08db6822337a444f8dea81df292c32583f4805f28fc051802e8107074403ec57b170501ee1ae8a0680c7290c3e586f706dd001e0038066805b1a8c71180630659001e21582e3083a2aac003859509ee01ec0168a4a80f728fc207805306060d841ad40779496284c4078853054a1682016c303148a15440ae8a430f9613dc31286830efa1dec03b84f70aa2284c171841d1556001c2ca89330c962e740198411177a160c1ff833f0ebe00b41a940778ef6107427b8aaf10fe0fe452481f9041a240a003c55102ba290c27b8a4b000e019c52287cb08560c0c31282110d05019e20e84f706062f3a003c303147e103c003829d00ee019c08f8a3c80ef03044668a3c80cf28fc003854d1a0a3024508855102ba323c4088a9d15c2218c66d809b1496103c17184f703be15845298377148629143128a171d6a25f43e78015083a2aac55783e300f601f41f6813314ea33bc108806704ca184c0e88de914923b7c27b8a450c4a341451f840f181238a420e845105c63a4c51e8bf3124e2c446718a2f0d8212d403b8a53056e29244f18a4b01061e043334077998e01dc22a84570cd239f41dc8dff0d92264437486af043a12a43568ead1d3a251c4ce8e211c1603bc3018acf14c2368c52e884512f22c0a077ce291496290463e8a010d220ab45308daf157501de5f98c0908a2331c120815b08b611645208c7b1cfa2554301856d0772368c6ff8a5d059a1b240988a5f12f22bf2003c55102ba323c604881114b2284451f840f1d6a026c4be87cf002a290c27b82e3083a150c5558aaf085a001c09a807707c601ec1f3807d07da0fac6f484d319de2ecc26788a501de044c088855f148a3414312811b147a2fcc3388927162203044a785e915c2336c4318ce3145e1b0425a82b7147a13dc52286251dbe294c6828de9149228fc2078e2914960ee405a8dff0d9206c404188f31b32100c6d0834514ba04c20d8c2110c26292c5248a5310fe3b7c6828e29055a36bc5908de902621e0c3c086668237047408d80c1046a2c3a09ac11f147904c6120815b08b6290463d8e7d0c0615b4586411f92fe28fa041ca450eea28fc1ff88f3010603044a788e5016a262a041ca45023e166457d4007947e026c0988253162a28fc2078a8d0262026c147811b004a292c060825304aa04d42a8815d191e30244088a111c523ad44be8a43083a13dc557883908a23a4c1f183ed149237a458d897506be01a45298edf03a202d426d8bb3099e229426589530ad629142b7862519b62a7443181b104ca2b841088083147a001c3098205009a28040d9850d0cce2ddc1568c7d05fe1e0449f8daf11ae338c6638bf30ada39f425a8a2f1b46210c59082cd129a151258dc41d09ee2abc15b806703a12c5605c808b14792c46568883b0d192c3e108849a94eb28fc2078059023a02f451e42418b2a29d403b82408c3b09342ca861c8b7314d42dc4ab3947e04a45f54a95949a107423349cb842218a2438c0a3156621c2177c2ef15ba2a544e585ec960f37a45248e930a892c0653081f7159d2b9e5068513145d2b1e56e8841048d2b0656788410d212aee5908844957314f44e3483388620b7c4194aab89ee122221eca5109f210f22d1c2e3081e168a554cb61148117f62fe8492953b28ec45145a3948e18442d181d0953324b41078a52952f2914382849e8e1b17b456741df88261c320b1ca4303c6077c0b1805107312a2e5258913111a1902464c4111191131e52884e5098d11962348ac108c92a2666d851319c62c4a510c7750a3a285c5f74247848e2b7454a89cb162d20465088c99152a213463e8b168d6f1adc408486390c628ec35c88a3144125c64b88a52884f109c52341cd926207320cbca11032d297e6e98a96929b374c58846c79ba61b1a34ecdd116211a6e34d8a9885f30be434e46c1929a1b0252ec94d1b7922b645686c094b722b46de42b5856a334a52cc2b519a9002e15a800a84d709ac6694a3b84d63352431c26b00151a4643186908d1b218c66842ef85de1a32359c2ef0d65091e123868c87e70c0c1f9408f811e2922290c1370a41215e42b8a468eaf06a43ab436b86d6294a083c107149507a65ba81e8946b2fdc52948af976a294208aca65022916be45785ae90b3203c42c4a258dee1f1c3d687a88bc7178c522437791160dda50dcb2b14a11f263e48a4a8c47188c52846bd8d7a294a4fccbb714a511de445847693d32f1c52949c1978a28f249cc9e9127122160a1888482df05bc529495792ae290a2dec9370b790f361e68a4a8e63270439841778b1a05da41bc837106a18ea4facd0505de1acc13589ed175e27d2284ca3f1812208c284481392ce2d423dec81311121ef24fac9f5144927064e082ef1922) (ReplayFast.packedGroup 6 0x37cc09386191cf6383435f8adf06521b3c2f580cb128e3a4c435854d1bfe066a076ca4d01da23a44f189d91bd2331c3f58df30a261d2c17c8e0d0252049c36781190bfe028c44d864f16c504ae430885f14a618dc221844113a618aa083ca3f1bfe028c705864f0d9e1bec71481070fc20b92090ca53148a284c6018630823329342558e7d1d263ad406540ed949a29244748a3c81971a8c1bb8e23065217ac010402d89ee279a007c211035a34140cc8c7b117629040d3884d147629143d88cc711462b8435b8ccf1486180c6478bf30bda2b9c3608a3d050a294c5098029004e008c0fc829d0bae28fc2b68da314ba046c0168101019603b40078121147a294c509888b1226046452489dd17d218ac32888bf0c0e12841c141219bfe04845228a531426175c51f882318123b7c682887f13ba27e444288091d6a18ac21a89371d26155426c8235154e336c08281650a260b3409481f3141e297c56f8e2905b61b2c7058ab5091104862bf8a48801f00340078011148a294c50985d7147e134a065c1ad148a294c50981a714860a742eb8a3f0022003c00680cb09a5046608c8a3c81db29142bf8de8819703b473e8a4d004600a40cc8a41035a29143d88a531426069c521829d0bae341463d88bb109a28ec66388a315c21adc6678603191e17b457386c10ada368c52e811b147a3b7c01580cb149237ac35a88e91be60e0c2f383ff160638a42248e0d1bfe1f8436786fb130626441948e85128e3ad43fa41198d6a0ff41c140ed835a3414522819914821ec466381a718f622ec4268ccf1486180c64785ed15ce294c509829d0bae15b46d18029004615fc32280ed15e9032e0d68d05148a066452087b1198e069c63d88bb109a333c5218603191e17b45738a3b11462b845298a13053a175c2b68da314ba00a4011812b1bd203b46d68db70c8a297c0118029033229040d68a4514a6284c0d38a43053a175c0958de90f62341463d88bb109a28ec66388a315c21adc6678603191e17b457386c10ada368c52e811b1be6383436780cb1b32008c0148199148206b45228a531426069c521829d0bae28fc0958de90f62144c73e8a3d104630245f98cc71dbe180c6828c8f18f638a44c88cdb064a3ad473e8a4d06ee1a8c4c18e231d0a2bc2065c1f9004600a40cc8a41035a291452981a7053a04ac0768dad1bd2048443f802d18f6009c75a80cb082215d2065ca4d148a294c5098a430bae28f40658a53148a284c52185d7147e046451a8141028613640518b08823329145298a131486175c51f8a3d023a04a443f8b3513a626a468287b1198e22ec4268ccf0c06323c5f985ed15ce28ec4518ae10ada368c52e8db714be39f452686b70d82046c4118c090f5a1eec76f8dff0146382c08c86cf046a0e5450187eb042e2b647108cdb1be617ac289883f064d032e20e80ca825728f435a83fd0705048626d8a4c820328f409381008197293451f811d0252049c2ca84670912032c1b381650aa2122a076c1ad034e0a74008800f001a03b45228a4314a6284c2eb8a3f09a503b65298a491bd239f452681ad1a0a066463d88bb1482069c4268a3b148a1ec466388a315c21adc6678a430c06323c5f985ed15ce1b04509829d0bae15b46d18a5d023628f451f882318123b7c0148027005625e4581812b1bfe300c20781211c16056411684c11d6a03b44d48287023a280c0948cdb0aee159c2898e21059a2b646f98e071c3a0ca44a387f51d0a38a44c140ed881e37a42888a4d06c203b42ca831b08cd08b652686aa82b3136c526412b949a136c0d68a451a0a066452087b1198e069c63d88bb109a333c5218603191e17b45738a3b11462b845298a13053a175c2b68da314ba37a44bc8b0314921adc360811b147e28f40138023005607e475a8159146a05040a184d9014614e411a812a82b3294c5248de914263b7c07688f3089104ae1a089a681db29342288e7d1b32177c20b8df31c5204d2016c1ad1a0a066463d88bb1482069c4268a3b148a1ec466388a315c21adc6678a430c06323c2f68ae70d82294c509829d0bae15b46d18a5d023600a4011802b03f212e425884bd1d6a00b42bf8a44805b03b45298a4910fe37a45228a3d1426175c51f882318122fcc3d88cc71dbe180c68289f9110a202449b84f719b636b428982cd0d3625346f98e0d0d9e00b45238a4914263002016cd9907b638a401640ed89ee1ec466388bb109a333c5218603191e17b45738a3b11462b842b68da314ba37a46d68db714be292475a86b70d82046c51f828513aa19146f9812b1c5208b45298a13149221fc51e8e291bd237cc73e8a4d1dbe04a407684ab026a0ec42868159174908b612f8e7d149a294c43f8a131dbe114409a83b108e608b4232412b947e28f4428812d02560cec1b3835e8acf290c6ff8c031c16280c36782171c4217aa2b1c5f31bfe381a29cca53142628d448985390ca21284199453994a6284c42c8a3486772934162846701be0cea1afca4d09ea286429c853506bd15365228a53142628d4328866c893f2914325849e8a8b25d45254543841e2cd2286c7b11409055e52084dd02ad13565fc8a5289a7291c27b85a2899f25f40fb445b8622104432044579b42296a216c27f02b613740c6896c885728f451f882317e630246828a410c0631ec66d85d887eb)) (q (ReplayFast.packedGroup 6 0x2acc5ea80a30aa2291c0cd864f03e624cc3f382e717c910662a28bf486fb368c6db864484ab12d4455424f966220fa0e5c16d0a3e0df420c416999e2093c677401f803e00742d94147828e052412a414d829a05a412a40dd802a005c2d940db8fb6036c06e81ca845b083c169851114a2292c0c6829d14821ec452986e10346277c3ba87571426224c44a83fb046a11c451f822d0aaa028c2694511841e0b4c525850d94a2294c4ef877514260c043148681126e248a283ca530c561d242aa80d089db11e43fe44b996062cc408f42d39496083c5298775142628f402f84b914821ec446a84ed16920fc416944ed9496083c5298775142612e452087b111aa017c5238a5109da0fc41f744ed841e28f452584b089a7108c4e4817115a512e622384b8897f294c3ba86750e92183a25cc20f148e11945258a530eea284c4ef8a3d00be05b452884f90962192c2e983ef03c20a4425c8975149210e411e85268973294c5258a130f1a0c4428544b194a2294c50989df0eea017c51f891d16a61cdc39785d10d0a0fe428586811246116a255ca4b14a6292437c887f10aa2fa2239c41d08f227f2233c29715f60412232ca5314961dd41a989f88543292c50982290c1508ae119822b0541117647d8938827b04f451e44499b5a16cc5274441808e0ff416483af159629ca20ac73903a10fee5098b3687b711744e743b19026292a1c1ca4b0ca22a2a1bec1ed10590dde52889a51436156c21a83a286d3105c6f9419d829206721b0cc99158d0d7e3ba8a5280eb336c03a43558eea284c468433b95a22a22194c0e115350c9e56c894c863f0304136866c822b2c8408a411f9b42047a03acad100e90c6e5688a0c82bb15440ae411f94ba047a17fc36315610be6528842f06a90b9627c8a22810729341648ba101050aae5288425125d0a1e188840084cb294c49689e8845b294c4f4862b112a1c2a0d6c931133106760b48506833728fc04b8127097d062e52081d10cc61f8a0acc69114c236645278369064904d65268595152900fe51e804709ca2f9c01f833282571f2c37a8c7d05dd02260aa80888243290c3a785ee8237260c6ff87de8233336c2898aec822b0d8c58141078a26211a076c60315a2032e6828cdb00eb338c015c513145d008670586cb1c4226444ce802080531e845cc402786ee260a011ca4f11b226ca007c1a7148606b45228029004e0a745298a13001e084431880231806291a011c1ad1a0a066452081a718f622ec4268a3b1486294c5228a13001e228c5708863191e0a741fd8c090c0608445f98a3f147a208c5cc86c10856368c52e811b0cda19443188edf0052008c01581f90196248c714807517d2137c0768a491bd6366447483fd0122177c20b8e7b0caa03fc4a68df3024e3ad408340759c5206b4522829d001e294c50982110cda032c4918d05033229040d38c7b1176213451d8a4311462b844318c8f07f630243018bf3147e28f44118b990d8210ac6d18a5d02363b7c0148027004600ac0fc8a4d1cfa01d473e8a4d1c5206b4522829d001e294c50982110cda032c4918d05033229040d38c7b1176213451d8a4311462b844318c8f07f630243018bf3147e28f44118b990d8210ac6d18a5d023618c411a8cdb1dbe00a401381f90bce3ad408a854d078a37fc66382ab0a2636b4166883f15b225341328af2822b39f45268e29033206b451f8a450052009c14e8e9308a2107408a8a4d083a2b8c2248a49106e043c46041159bfe0aac0518551020a10540948127097a16540f48bd3091101d66cc88e90bbe105c5248de9129a37cc70686cf132204546f98a5310fe29145098a4307f628fc51e88230cda194431887c70f9a08d45f98cdb18123b7c3018d05191e15341be89a9078a1bac59a80a31bfe1b4c2d585c9198e06744ec84bf05561bec70385770a261fac09481271b5a267470e831f033612ac4a38e870d4a1bb474f84ed00e904562288eb5160d041e56f813481db29044ca863c819706b468281991482069c63d88bb109a28ec5218a53148a284c00788a315c2218c647829d07f63024301821117e628fc51e882317321b042158da314ba046c3188edf0052009c011802b019624ec49a818b149a39f475a845101da205c5298893028a1f1c3e6823503f2300c2f3845114a6284c76f8dad1b6e2b644a68107122611340958deb1be638a409a40ed9b3223a42ef8417129a38a458340cb902e05140d68d05033229040d38c7b1176213451d8a4314a62914509800f11462b844318c8f053a0fec604860304222fcc51f8a3d10462e64360842b1b46297408d866d0ca218c411a8edf0052009c0fc81211b5a36dc06585e71d6a2b6434e80ed102e294c4498145148a284c318823507f628fc2ff88030146193c226882516c503b6083811505fe29342288e7d0fda37ac6f98e290269032e0d38a43191e06b45228a5314260a7400783fb03322904108842b18f630243018bf31a0a28fc51e88231732368c0fc802b004e00a445d884d1476228c5708a5d10c61b0408d81211b5a36dc44986330c52067440b81450c621f1c3e6823519b63b7c0118d990c8a25340768d99102e294c4498a4514260fec51f8a3d104619b431887c70f9a2fcc66d8c091dbe180c6828849110a275c5438cc7149237ac75a87eb0caa144c3a582f911d2) (ReplayFast.packedGroup 6 0x29440108009005100c625080f6805328f429c816313be2944520818d0aa228fc0148353006211944e58a491376209c01e4031948200a4528818d05f100a65208539147e00a443f8b69149100a60148a510a7214745208a3d008e13940b1818d0eea29f43408749126e2d94491845b146624740e987b68053294429c851d147e0a64520818d02da154427c8a3d12ae16fc47e81ef005226ec43f8a4907fa2e4404c8687045e03d42048413021a0672014ca5109f2290451f8957147a14e43ba816313be023c542816d14fa1a043a48507126e2d941b3892308b6264c105894e804314e40b18c7d11762944520818d0fa6023c749816d09f21dd451e8d051bfe38a40ef80e50c96057451d8e7b0042294451e85390eea023c0ef815d1cf631f445d80e51476192c7148163148206343e98e9302da154427c8d050a3a3b7c0f584ab1bd60f940f889bb112a224c5bf8c9104b2086c523880f12320c145f985ed15a217a45708eb502f612cc08b823505320a2c603802908de2afc63e88bb147629043e98ad10bd22b8401883e51bfe006456f825a80631c6405380308053324463e8a410fa613e4682806100510086010816d0aa213e421782030a8e29ac1738a470f9223dc48c8305170205ea010cedf03d612ac0f88deb07ca26ec44a889316fe324412c80211376277c520818d02da154427c82e30c1e01541db8589090a10d4252863f021e1b6c1fc81f911d6028448d8397079e10e41cc840d03921274271819c8043291c169880f12320c145f9817b0bda2b442f48ae11d6a045c11a82990b1a01d40108ea5120e11bc55f4031948207cc38c80310a3d045e45d8a3b192217b456885e915c20f9474985511bfe2f041f785c10732045c603802908de28a456f8075004100a67498dff1d4a121401082db005105ee52389df031a154427c8925042a08d414c817b00be171c2e681cb03aa1c2c58e417b948e0b2c42e8829104a18bc0bd42158aa22494523816d09f20b0433082cb042a20a44128afe843726ec4ef8a41031a05b42a884f905c6183c02a83b7090a10d425984a50c7e043c36d81c907f210e40fc891b014223aa0f8c64b14a212fc410860a83bf2944520808f150a154427c8539147a28fc14c81f10a3a10bc0ef8925043614e40478a51147a2d24523880f150a21fc5be857501821044304872c8437292409582250312088c5c941f1947a2d245238a410a7228fc0b181f114922da20f8c77510fe27e4340893715ad07ae29c8a5110fe06e425f8a46833b063414681eb1095058e526871d147905760ae8a471232192c27c841d0fce1544520818d02da203c0dc8a490ace1b8c320847308f2224c1428b8111aa1982047c539011e284c525408f8a722944047823d02c624b45258b370dfe1bf43ba864b07f2153428e8a7c82c714e411e89df0eea058c0ce8a3d14a21ce451f80a30532023c29c823d14960fac269419d949221a42a141639426292a047c23d0a722944520818d1496284c0f8808f02c6291c169891905f21004132831112c625842be4163888e2902047c1f10a72292c5098a41047a1dd451e8a51147e1394321819d149628fc0f88a41011e0a1c51e804714a213945a48a4701460a6429c8a13031a08f449689df0aa213e43ba8419095e19d413284b112c625841a8857d0872058c46e87b714650676524816f10160c1c396408f947a2d245238a5109f207c42a88a3f03be028c14c85391496284c520818d047a24b44ef8775011e087c3ad880f0832209c10d819d08fa26a4491822d14660bec1a882850f56217c432886107ba10e41f083e30d26129c0f982650256089c26b82510b250676523880f014615443928b910b86017c10a83d5071206741bd42519186094210dc18d083507c629c8a4b14a20f7c00485391496284c3ba83df0c961c7c11e851d04ca27c44968385043e101c11e85391496284c528851d04ca258433a88951126087c3ba83df16fe192c38f816f12b626ec4968a41031a277c2a88a3d07b218fc08786db0a96095c253898f09ca18e40e481f10435101e5238919101e110c33243df8a2228fa169ca51031a0b4a11eca4d147a1fe429c87751496083c4a8403d9482011c0c6823d052a00f21edc00b0d750f6652084dd031a055c52484ff076e01540f983d907be103420385330a6e0f6a2b3c3ff0609134e509877508e215443708675112a224c2694557981228444f68bf2811f14e450987751492083c0b7403d807a023a257ca51147a28fc3218223095d036e111822501b5153627c830104521d241674539841e294a293cbf3124d0fae32183ea826304c453040a7814e072222eca1717b90b0602f85d307dd036e51f829901b509ce4c0828f0aad087e505845c8257138c10f40e5825609ca06dca4906e628fc520818d09ba055c29483df0bc22e4c160890b0f8a07b455980e501b512be11283fd06f212bc0e84511853221c212dc0750041095e525891111de196207ac0f504ae096c46940218d820f4c25a80208843193c06c42558d8209541e9cdad148e2c8425c43b781360f8c48d4351948e0f4c5b842fb87120d442088ae8822f045c34340af947a0ff451f829901462ea4559855102da13cc24587e70a2216541cc8057138226bc04c808d08260bec05783b685f70dd41b783c108420bea288ca3f0532))))) (q (q (q (ReplayFast.packedGroup 6 0x222c5098651033501465a4820900a107be1c1819b841e0daa065c6d7089a200430b40519496291c4078021122604cc3ba888b142611c4028820f0a9e0daa028c1ef1bd636b452385e70266292c0108bf3142627d436284b51a0a30245088a3f104603c451d89131116203c6028a4907fa01b45268a51083a39f4749845109f2066c0f88e291d6a014400a801b003a1f3c5c386c918f6264408686e90bd206a4570821d033e1ab47568a67133a1e6406583d280a304cc528806d149a13e40b680510ff907c61b98a4883df292c0998775142611c4523880f0042244c445820f03de153c1b541ef826629440368a4d149205b427c83fd09da01463ba8a4b14261ec446a8021148e244c445880f180a01420cdca3f07920f0c1e385590fce2be202bca3f0532088c396894f00ae066a065c10d019507ae42086f080e301c41d541e79c0e051c56140f1848e2104078407180e2263414b812f846a04ba0efc38f071614b20eec19f05e907660e78450839b3a140e64173834605cc36e41d59b5a291c3628b311159074e2ed86ec839f251c37641cd928e3a7a0e5ce0d1c45072670586cc835b382c711400b80161ae20d4cedf0d5d069e76f844e833f3b7c254419d9426294a0cbcb350a0d05de0bb8a4282f7197c17d416792360d420b1c61d149905860a0852082bb0fec522415985ca2942095c55f025504ce1078a52825f1854522411d90b62942033c06714a1045e09d8884822b04541e9410d85de1a32082c75d065d014651f812900a2041207ac329124103c60cb8adc812f12d4365408f8a2e37ca03cc18d053201e2036c08f00da008451f81af041e294a047c09700da00840478a4915c62c9c5a48a4681cb192c06086e6811f023c5b4409f8ca609e204bca4b1426083c529408f80da29043d886e10b6a292c010809f01ca023c37b89cd0ea61ca404b8a410f621b842da847d0f7a28dc0994097812e1bdc528806d149600840978a3f035e16b424f409794a602bc3ba86510ef1023e072806d1496008408b8a41013e01b43d886e10b6a292c010808f0f7a0564525809f14821ec403686e10b6a008404787bd146e235452880e500ba08940b3861101ea06a437e83b112ce248c30584111226269c04b80f081eb290452880e505ae292411281670c220174525809f0f6201b437085b50042023c3de8a3711aa26544e6863b063e058402480f508760d0c0e882bb06ce04341d88967124620c408e4159947e192c5a8888d04122a9208bca53111606bc28681168267248c3bc412f885e267c0b684ff044a2ce40f341178a0a28fa086c05d02c20c7c27f81ad039a05c40d181fd0dba287c0f9408f94822944072809f00da1ec437085b50042023c51f83b104421bf43b886dc81eb01740d3830f03b9039604f806d14821ec437085b514960084523880f0706083c057ca530eea2fba047c49102ce0894047409f9496284c471406d80da2942047c437133e0742036ca4b004201b427c808f041e294c3ba89df1426222c17084e90d0214340b685510532249449b89230a0e0c2c5b284cb1482139c05780a70ef21bdc04f40af979a25fa053c8db169a07ca050c4c309f210bc1df86430a361cb40598732813f1ca4554408f949628fc3258021041e294c3ba89df1426222c18583010a1609bc004406d8042292c1aa820f14a50186238864b0b522a9202ac76502b100a6164868e8043082452885390eea00845258a1300521d2444a8893025e144451f40298a7200845258a51011e2a140b6855109f228f402a806d0a72292c43f802900c2292c528808f150a2ce4112850c8053294427c8029059d01b6524806d041a2ce2030ca3d00aa28fc047816d14a213e42a880d1149a1f9c1b38a4b0c1e00a43008c09142214e42ab8ac71476028c41189e50eea00843d88a1311aa38a45428d051bfe2fcc4fa8061033e06340d48b390602253c63d8467013e00f434681d9039e2eac6f485e91922328c1128ae117323b7c75a825480c3293452884db0fd200a629c877500421ec45258a1311aa05b42a88a5109f228f40148a49014210d42608749054e26ec44a88930452108c09780c10c6228fc55987350146209c0308b6f11f902860148a4914a214e43ba80210f62292c50988d5011e2a140b6855109f228f40688055147e028c036819f129e2acc0f4806080db28fc05180d10eea1ec450988d503d2018455986d511b501861b389b503e50156047860f148e14e4525802114a2246432582a1001100a629c851d0042292c509877508e20e8c02a88850051015602a8a510a72292c01082d7148e06e40044055947e028c0108a510a72292c509887f011e1dd40b689e30a3a13e428387490f6223545428551147a29343f384f300aa0d9c0cf894f17da2ea4099806d179a1ebc089825e80ab023c29c877502da29444f18a4b1426147427c887f0a0e28f43a48a4d0fce15444f28a85147e0d9c26d84cb00aa0f044c9820b129d01561888a3f0146294427c85390eea292c509887f0e92023c3f3802105ae291c2a889e50f6223540b680550182301447283d5179a198202aca3d0a72292c51f80a314261dd401087b111aa023c2a88a5117da17dc1dd897e807b2a840574029926e21a40b685510eea1c2c2888a3f0c8e21f414880a515a5008629c80211426292a010ca4b0a72) (q (ReplayFast.packedGroup 6 0x37a45248985066a01c66d68071148d0b3e04d83ed07a10b361dc83691c0d091635980f11476228c66d82f703e20cec1228b1285970c9c598825484a709445988252858f2b0c5988368858337ac56142bb87ca0962155c5af1162368c166403d8d6600f403642a7836228441b042a19d5e2d1a0d3cead034d0a667568b46852f368c52e41a99d6a06a20e4c86f03910a3636381c8850f12d40e4426f90de1b2212dc6c70d91096636386ca821b04342f4425795a217a212ac4171299094e20b8df484a32b646fa424f850a09dc336422994da01ea10fc21f1481055e44882288097055c02540e782ca039a089c11314a5091e2848a3f1812208c08641d5863a075211fcae10d6e075211ec6630ed908be663897d10ee16ea116c165154d01566d68055148d047652884e50cc6047202ac05500f508a64df866a844f1d343a885fc81e303c403640e381c61762110ca53142601aa10fc4dd08be070a10dcdff07ca1e62101ca53040618ca10aca7b0dc5080e596862a83fb0b8c01941f1821a338a0f7c0750fad07b62a8830f0c2205ac47541eb9bfe0f9432641e38af229320d1c4511cf5066e1f28ada805b331c66d8513005a29820cbca4d09b604d20c7c92b148d06164d88bb082e7381c06e8ac282b3336c28980a70d29055e26d8303058a0d7419c4125864a1a8a089c9d30c59029e64780a7148503d623d847f08d103be66387cf07d205a458040e784960612071c01f029a2af206dc3a115c902de6d68a4715c228e425c8169145d02c62898b12814f290463d86030e1902861be8df280f736b4523824f064901e60e786ef0af23a4a038c985173e1f3c566869e80db1acc129406b94a6224c340406194b2228a02ec19f0ad1015e428898711c100f60f582ee805b2b3c2678ac0804301b45268a4b007a29440108a47060600b40368a4d14a200f40108a4705ae290418182aa805b0e8c21a8b78804300f4010802d1496192c528887500da293402e806d149a015c38e405d94a60e8c5098775086a0c0426d810b09f2132a02bca4b004200b448a864b14a200f443a8057142e0fd42b28817103228dc030405780da2934528802d084a180401080ef10f500b65288a4b004200f443a806d149a28fc02b8a4713a20b5c27f805d06ee290450b802d14a200f402b8a4705ae29040368a4d06060aaa016ca5307462d7443c84350aaa12044978079053200b45a283471525015e5258021007a21d402b820f14a6284c5ae4057804201b4525803d14a228fc526841d00e2294c50984f909b61dd403589e30aa205b443a819710f21204492849706ce015a038ca5100da293426d8a3f0c8601ec0368a4d147e089403880a114a101ee0ac83070e5901c621e88ae80d7292c010891314a200f443a80c1060201aa02bc3cb1325014652989ef10f100f60368a4d007a294420e403d807a2904525806d149a0084028807b0c962454528818d09ba13fc0388573014e25dc02b83cd002a0ffc11f405794a200f4520818d1496014427f8a4900da293422084dd0ae601c40ab802100f624543258529044225dc5a88057111a22240f98a630ece127a053c0ef14a501ee5a4805080e3285c2ad40579492293416380f480a300f45208a49149601b45268021148e015c02880ef041e294a028c06d149a292c524803d1482291c02b8051004201c4509888b0b9607ba038c03d00da293452880db14a5015e188880f075d01460368a4d00a2107452840519496008402889150c9600f4520806d149a015c4458a5109f2063426e84c480af294c52580510c9600f4520806d149a015c02081ed14a213e40c684dd08ba1edc0b68211151e1d140f14057807a29040368a53149a292c0108051122a192c52884f9031a137422e84cb098a0c442a283cd07fe08fa028c06d149a014420e8a5080a32d24028803d00da29345208a4700ae29442168a4b147e284c010888b122613e401e8a41031a01b452684dd00d629241fe877517b6293426e84f901c62e1c2a0816d032d01ae06084c480af014401e8a4100da2934528818d09ba089a028ca53007a2904528818d00da293426e8a4909f2107c51f84cb02da152403c80b700ae2d1201ec06d149a00f420e8a50807b04cc01e806d149a294451384f90f621dd45258a1302e6008448a864b1116131201ec1330eea292c010888b14261ec4524806d149a014401e826300d6291c5288a4d083a293418184db00f613fc51f805d14920b241fe89eb100a239c1b3808d063e01c2035c88b1492284c526877504c60b241fe8a510b96107426d819b0616201404687da807b01b4526803d14a2068c27c841d09b609bc266403d80da2934524805105920ff451f81330eea292c010888b14261ec4528841d09f223540b6803d06060b640c78bd101ca0fcc2988b44807b05b409987751496284c3d888d514a213e40368a4d09b6008420e8a3f111629245238913007a01b45268a490a7a29440368a4d14920b240358a85167100f626284cd044e132c0608311014e15042a88197124a125c1b3803c814f0c4452580c102da04cc3ba8a130f62235427c806d149a136c010841d14920b241fe80a707ce1cec39e806b087e2ab41bc40a7947e2934235849513d60d9c52488db1096029c36c89af0d4e0eac09281130162039a035ca4907fa021c03583ac8337) (ReplayFast.packedGroup 6 0x3a42778bbf07ed054e0608786810f294c21785230fee0e941bc88f8807f03ac27283fd013e08245228775142621fc3a48087013e21fc1048a450042290c509877501d613940238a4707fa054c01f80eb044a05ea01fc117042e248c5198285032228fc3e5810b14ee1dbc47c813d013a0e9c01f4087949a2f6c1d78087021628fc0c880c10caa2fec5c34191841229145098021148628cc04f887f16f60e9c1cf88f90616116c051867e80df2914085806e82f7147408e830706121cb20a9c09f10fe082452280211486284c3ba80eb11ca11c432886a9044a147408e822306f104165228775041e0be2075ca5101d6293426d8029149a136c39c820d02a503ae075820f14a503ae520809f041229140108a430eea284c472887f08e2194410784d4813f294452581330412291404f80211486041452480eb0882293423e830311f205ec3ba8a1313be15441db8191147e250c1cd8b7b1466233c2a140eb948204cc1048a45013e04141818a4907fa0084521877514260f145d188e507e2083c23883f9046a030451f83530cea028c2a08387111e29344c6839b01d6231a0bdc209148a027c52483fd020a0c0c0998a490eea284c1aa888b149a0b2426d841d04c6086204fca4b013e04145248551076e232c51f84f706060824522802114860644529817b085e061424f86f7102a29020c8c209148a192c0108a430f960c0c1fe877514260fc43418a3314821c1c14280470b1625cc47c409f9496027c1078a5282f7294c21785490349027e08284f714920c341818209148a008452187751426222c3a4817b0a3a059c520844109ca20545268b85065a28fc29284e5008e08245228a130eea06440cc866311060d240fd809f0e1505ee08280ff1491059e1048a450eea284c445874909ee0c0c1fe802114861bdc3d88ba311ca0fc42388271046a19443738a21149a0fcc1648bd1068d03fe1048a4514260c0c3ba888b0e920084521806f147e08e427b83fd0d560aa427e8a4d09ce138452085510dc21ec45d188e501220c7c2d282350caa03fc37382f306c104165258105041229145098132820b29440998a4b0e260824522802114861dd4523837b135229241fe8a4d125a234423e855104ea083c132867504420e144f8889507f2233c3b38b7f14ca11c42e881231466276c51f8a4102ce05ec02482850f6a19cc272839b02090dee1bd88e3041229145098a4a86f70dec1078a5286f71c4c5258a47041229140108a4314922934528877507fa0df43838b0b0e0a1c0c37b83f91482011c272837b0442248c337828b0f6e02741c18b6914910e0e51f8a77021604f44a5437d949608245228021148629241f28a4d1cf638a4749849f147e083c5b48209148a00846478a4317e6249c16d806d0eea36b46f58a490e6236646828a4118f610ac30188e501da228c23880a1048e19440a680b717de025c0cd830103d62644146437b841229140108a430eea292c381870507f21d2439c851d0ec60c24396411d91f20af408e437795920dce1b18ac286d7049c1a7402380463852039c07312950d860c4835c8197292c5098a470816244c52087b10dee20dc41580ca83df05944788487015607020f3c403009e065a0a4c1e7029205ca0d6cdff0f3206b43e783e91c0e07dc0f743478a620d1a1aec7c1155605945af4353878a0fe459a4087949a0b242728087075214b41bc430f916e37fa02ecde9160629240a58ac3061e01742f98796842f24dc1de4205948231ec10241b18d12010a015ccdb036200aa0b9cdff1bd229243cc81ad02e6085a150c299054215e474987be86a30de44a5434f8b2a10743fe834f0911079e6f4811f0fae37a45248799035a079c2bb43479142287219ac06d191e290c45c83348687292c489880f11e621d432e433981be1e4219ac1f110762ada197c4f709310ca627b82e302bd0c3e6ff8327039201744ce821b035a37a456243019bfe0f942d841b18362323c5218a4118f6180c58b8ab680bb29444c8805c85f72b6c2b181ca85f3294c43f8b5a8577192457241c7838e07420f1cdad01422b240cd82bb03c5053636288ad003e053429f833a83c726440f1407d949a0dd41c8807d06dd03be6f480ee80bb299c0e7805c834f0f946ff8327043626741958ac3034d0bbe6d68b2104b50b3608f828713221ba40d4821d033e0a641668a668263007c0a680dd02610bb65298a130ce9078e37481e283a707340e941e3835226741768568834f381c4c282ef030a0a3202ec299034e01720e9c1d308a2078a146caef0dde06a4146821c83bb0a640cf41d383a6077217bcde90142381c0e5899d0da201c4177caef0dde06a417a828d833e068e14c82a103461efa047cdad14721f5c1e9828d13221ba40d482f5033e0a64533808f13390bb6172819e80e337a40508e0700e107760d4829903b90116022821685cf2674172ca67053103be3cc81ad01de0bb2005c2b500150b8652c800a85b700f452c408f8f3206b47098e150f9e381c46c808e82f30c6c01540dd803e03740bc40719bd201c2166c99d0f3206b407782cc85b31fac561425b9b5a291c12d826f05a72cc43eb42cb9b5a291c56482ca84b30ee41b441ef83de2b0a0a5c259142a0a32011cdad148e37a45248b23163e384c3e780230d3d01c6169814b00e102866d680a085a7))) (q (q (ReplayFast.packedGroup 6 0xdd41b889bb14a20084521815d1482139408e866309060de206cca471b323a4c228808e816f37a41048a450042323c63d88bb1486290430186f1041e294c6cc8d05007e0fc42158bf314ae091c07680b7014203620b3ca53148a284c2788be882bb29145298775142611c426a865111c905361c688f882932a041bc40e39586038c1b44147843604ca04fc6e9013d021e0d48086806300c45254105948a1f2c52987750bc62a5c3b781e50a49027e0d48a67010f0774028c2f5030a0872018c031041e294a018c209148a027c509810514a2014404f8209148a0084521830309ee00c44658a3f010e29143ba8a1310fe1d240a4408794a610bc0438a4109ca20545d9849e806300c42644037877210aa018c09f10ea014427b8303041229140108a430eea284c3a48149147e001c526809f10ea08245228a130eea1d244f185510042290c02884f7060600dc051840f05c60cbc41c81b30f8627ec070817106ce051c520804709ca13f440a81570a3a1a1404986810c56248c45e8279006105265228a130eea0fc43e84147948a284c3ba86f70f6205745d1831f16a903a618180ff06660d041a2833d134e27ec54f405180a22942043ca450f62192c108850e80a31a6401b809f010e03a4526820f003e051c1838050828f021c0748a4d013e00dc107801f056e0142099c7d71bfe0522028c20b041a062a00fc209148a284c3ba8a4d08a239f40108c8f14862fcc16d806d1b5a291c7498de90e62366468286030dee1ec43728ba31146276c66d89270f9a2b8455b80ed029a28e405b87d70296007c1888e2913221ba40d4821d033e0a64533899d0266284c2f9805108162b6c47a82d8826705cc0a381ac803f0824522802114862fcc0368c8f05b6228c6cc87311b5a284c3d886e5124e05346828ae1147237a43018cdb156e02dc07687d7029623944f1887f0eea29342288e7d148e3a4c00f8e131c2a1f3c2f988d9136606b42f586e9035208740cf829914ce38a44ce401f841229140108a4317e601b464782db114636643988dad0f621b94493814d1a0a2b8451c8de90c06336c55b80b701da1f5c0a58a4d08a239f47498133041229140108a4317e601b464782db114636643988dad0f621b94493814d1a0a2b8451c8de90c06336c55b80b701da1f5c0a580c1147e18ac52684511cfa13940238e93061e38a44c886e9035208740cf829914ce267456d8ac3003e09fc07541338f3217ac37481a9043a067c14c8a671c522672095c209148a00845218bf300da323c16d88a31b321cc46d68a130f621b94493814d01da341457088e5018228fc4f1887f0eea18ac52684511cfa13940238749148e3a4c6f482f1036a06dc13380eb061e38a404740eb82ae19f41b682af0ab903a6104812b013e291c1048a45142621fc3ba820f0d02085c49180ff0042290c519828511ca31f404384e5008e323c5f982db0aa23a4c01b8de91b32341441180e91bfe028c2f280eb0216116c7148c090b4e24a408681f7048e02dc09984c30476070a099cde91b32082452287311a0a008452188e518fa323c16d810d15c222b41438b9905ee336c2ec40eb813e083c0438037026603a41048a450042290c509877510fe1a0410b892314660a140238a4701d628b411985e481d7082400480a3148a284c0108a430eea21fc3408217124623944f1862b09ca011c2a880eb0ede08c2099c209148a00845218a130eea027c43f820f0d02085c491808714660a140238a47026628b411985e4826708245228775142621fc3a4802114861d8c3408217124628cc472855102660a142728047041229140fd8605098e255415c80b30b1e07bc1588b8c82672fa45328123132e08aa095c009147d03fe15882ac81d708245228a130042290c519828511ca1394023877510fe1d244f182350f9a03ac532899717ce16643d28367097a07a2075c60504d2055c0c081ab0c3e0b442a940e984122914509802114861dd443f8681042e248c51987b50f560a144f1862b09ca011c523891300a227cc18584a10f0a1794157809304f6055c4d188b3116a1a5c1b286a8810f08245228021191e290c16d806d013e284c6d68e93006e37a43988d991a0a290463d86030f621b944518a5700ea10ac570814d08ae1f5c1e982590296021c5268e7d08a2083c06c8dff1c0e072c2f586e9035208740cf829914ce008e0118b2281b308245228a13149a114473e8e930be62b6c2f586e9035208740cf829914ce38a44ce4087813e082452280211486290450988e50ca21dd4238887f041e1aa201bca51006e027c1048133007f29145098104806f00dc1078a52806f00dc27b830d0606027c1048a450042290c3ba8a1310fe15443a4803f0882139447c8a4d170a0e7451f8945032219443298a2117e20894268403f8412291401b8021148629041f88a3f1196059c07f4037806e083c5294037806e027c1048a451426041201bca5101d6027c01f8087030a03ac2728047148e0ff404f8209148a00845218037147e1f2c325849f123229dc38387030dee036457283110ee623e40e2828b0bea04f44b940879336021a01bc03f01d6294c01b830706121cb201bca53013e08940438561085e1524095804707fa23e45f38bc3057a0e941ce83a70cc6088c396894f006e03e43c38b8704fa04b40c481650916) (ReplayFast.packedGroup 6 0x1bdc1da4177948628fc3e58176836b1f341ca41b3948a1dac3b78094836328fc3e58a76835b1c0456a840282f31f946478d0502f217b20d5c35d03e6038453f41a582e205ea0c8c30309ee2ffc0c781b106ad046e4ea811a8313006c00b8a4d057e065a0bdcb6b148505ce2258a5282cf083c1af415d849a25fc04c83ed0c69054e09488fe82a329045218603191e31ec0a88d070c9628fc6048bf3104616ba0a8ca411486180c63d88bb109a323c0bc85ec804728fc4e08023135d046e52680430e42046a0a6c155042214bc4e341498ef6178a09fca4709ee07f2017c2350f9600ba09ec551045904ce108820f166904be50987cb0de6247a095c8330b3d00260048a52824f222c529411d8606291a08dc4db174904363018a4280c7290c4d48a3f0ba61f2c52a80628217047c58180dd0d29036618d80d8811f023c17785ea820b2c0c52f874105a50406451823e8043008451e40eb850a09dc33740e99b320d8c17e86c4808329241fe82c3018e166c20c4039808200e41cc81c681c7292c509864b060903662898b12818b094c18040bb808204fa05bc6f70e0e2ca204fca4109ca011c0e0409d93aa065a04aca4104fe011c2728483013a0d440e2408f87a61e644ce828d14ce26143778e070352028402888b1033e1d8414c4021841200845224075948231ec45d884d1486180c6478d0500ea17b2046ca4104fe011c3b4408385321142040c7f30c1a098203fc755180101f63f7892280df2b240324069822a1d04581406586c60c9a018c36304dd00ae64782051485008e142812e803f292c528820f14a601fc1048a450eea25440158007041229141078a530eea00ac0108a431426294401184e5008e007c3e583f10c961dbc417401f948e01fc0158a51004613940238031147e01bc04080650612130c034801f105d01a61c6807c80cb00c4046806500d228fc0158023075e020c454825f147e049c523806f0102007c03f8209148a083c529877512a200ac528802309ca011c1a784bd105d02365238a3f00de02040158023075e007c018807f041229141078a530eea00845218a13008e26ec528808d148e28fc03780810056008c1d7801f14a2030404184e5008e056c080876903ce0702046c61301fe0a143b48784810709fc01140818056083c5298209148a00845218a130046011c03f803113761dd4528815d00d6085c491861301fe0a142f280650102130c0a44081808e270c3c28663043d01be018808d00d236641048a450e6234141078a5300422fcc51f88231812323c16d802300de291c041801f18fa043457088ad010238a41888e7d1bd200ac03f877512a2284c52884e5008e023c1ff8313081637fc06c8b9917ae09fc0808134811f023401180470e550236011806f148e28fc041801f006202045288309018a13940e886630905007e03f8209148a083c529877512a2008c00f8a50810328fc5238209148a01fc10783a3086a294c5098023006226ec04680bb145a0202046cd99041229143988d05041e294c0108bf3147e208c6048c8f05b6291c0418a51004601bc03f877512a204ac63e810d15c222b401884e51c5239f46f4802b08a20e8c21a8e9314de011c4f189bb19b607c438d827f02b6023c133830f01d5020e0158209148a01fc10783a3086a294c0108a431426008c023803113761dd4528815d00d6085c491861301fe0a142f28065010203141bc866302a100ae1048a450042083c5298a4317e601fc3ba8a6f0aaa0e8c21a89511d26284c528802309ca011c01889bb0e6236646478d05149a39ec0ae806b042e31f44918613050a00ac6f4808d06060cbc41c810512e2025451f8c090ede38a4411840f048a336c11a88ad03e203a438d8daf17fe0d5c462811f0fae1b9c04b80e30176264417d8083133a128414688bd023502361048a45006229441078a53137601fc0118a130042290c3ba8a4d00d6085c4918613050a00ac52380ff011a042c0b381fb0105023603f8209148a083c52987751426293403580311376085c4918a4701fe294401180211486184c142802b02ba13940238a3f0bca0194046808306f2130c241408d841229141078a530042290c51f8031137629340ae8023008e01fc3ba8a1300d6085c4918a4701fe184c14285e500ca29441d1843509ca020406283790cc6120a041c78517ce02d415982830701020652884c7016a1e12015c14d0726042c3398a3e8047292c1048a450042323c1078a531482290c63d87e514b201fc01889bb0eea29443988d991a0a25441d1815d11460fc47498435149a39f45708c09085600ac22888ad0772001c22b82551b5a052c0118a51149a136c03f803107220e34014846301020dba011cde9016e09646ff81331c0e17ac011809e80ff01fc3fc8a4c80ff020c1078a53041229140108a43006229245258a1307fa0dd41b889bb0eea294417686810a3205741968a41086a24dc02384e50cc6248c30982850f6e0274480811d09ca011c1fe8375011a0e2c4a5887306f212ec027807f0f1d04765bd8a3f0f96042c4a5813d0a4a29dc5234083949204743fc8a4c80df08245228021148600c41078a53137629443ba8a4b14260dd408e8a4d09b600a42bd806f147e0dbc1fe83710512198c04181df099a14cc5bd8a33100e054a08ec209148a083c52980311496)) (q (ReplayFast.packedGroup 6 0xb9206eccc704b20374561419b95de1bbc0d180508333366417f41858dee280c2ee85c881df179c077417d804e05e60e68079054201420a3c2c5092a11b2008c0110cc6063c311881b0ea6017c31341438652291a06dca4b148a28fc3258a430102036a088c11102830bec0cd8a488263331c193813104a904464ce8082821f12344fb833906b10436083802e820328fc02c89a6810739f452681cd03b2020c02840dd81ba12b2019c411148e0b8c01940f7821a05e2078c79f12d503b60ad827f1389037e04580f6812f0a1c50a80968197030442840c587fe179202aca3d0e3a2932016c20f0286291c0a08137180236646d68021198e2fcc359826b00fa28f441180c5181203c44518a4b14a208246828ae1147207044d08a4d09b60404328817311020ab444c8e151cfa1dac08881e70a8223b447a82bb03f638a42898cdb020e1f5c1e9814b1322032c321820b051a167c2bd837913860afc6058049080608ac63d80df021e295c01680a1010e293c02a8dc5192221b40da8452819738a40108cc70d6609ac0808dad0fae228c5708a3907a6052c4c88a4b148e290c3d181b50f8e29843f58a4f033d03165238a4b0ca222041568143026e01f410781c1041205cc44e876b0d1609c203ec20f00f9020651f86f704ba05f42eb407d9496291c51f86a1101e002452840619b5a1f5c6ff80c5148d00fe5218c8f085500c651e827f0022066405e8a71172d00be6ff8dad07a6051c14381be804300c45248209148a007c5238021147e292c10781b88043083c0188a490042077452540219c52291c00f85e71b5a0a7c362803114922bdc51e88231bd208246828a45148e007c2f38021191e290c6d68a4b00fa2b8c1768a83033a203c0b38e7d1bfe10445f98c09043e01b40608cdb00c20cd4570871b16420f4c0e48991007e26743cc82fb1c2602840178081003d00be2ec8c7d058600bc09e8a0e80eb2674368803e8063292c104802114862914107835f00ea291c00f880f047e28fc5b4803080fb0824522819d06be01ac00f81dd042e2b5a03ac0750042290c00f8a47101e083c1048a45033a0d7c0188a3d027204dc09d86530e0a1744278877f04f228fc02480910bc901d61fe8a3c80630824522802114862904018820f057206745254031841e082452280310c96292a018c01f148e00845218209148a00c4525880f0196294a01fce7d149a3a4c22881e28063292c0108c8f18f622ec5218a410c061bc41708a3b041229142f682571a0a2b840ea8dad06be01f40c28075164237fc1f28031056e007c52386f70bce194c328842b1c520b2c5648799133a1b4401f89950dc22aa40358bb90e4e1e7203ec3e51bfe007c5238a410042290c1048a4506be323c63d88bb0c061bc41708a3b0bda095c6828ae103aa179c6d68a4b033a194c32880ed085638a4590803105962b243cc899d0da201f46f58be9007d01f600f8021148638a43688209148a194432985e71586069c1808e9303a607f411c807d1cf900fe5268e7d08a206ec53381cd1d260c0401f82c08377073c0dd42ed8412291400f81dd0ae90bae6f58a4907ca025a174c80f03d10b9e63d85ec820f336c08342d98f120b6216dca47081e005216cca2f04123412169c33703a105665208c7b117621345218603191e17b418d8158851714440048a3e83af26ac524828b03ae16120a7ca4104fe053c4a0407384fe011c2f2808509d6082c0c7894f06f201ca062ca4f018a01c207bc79f01ed06fe4c881be83c71ba40f141bf8dd206fa0f1c2e500a106fe173805083770a6402841a994a20b2c0f140d7837606fc06b412982520daa01fc209041e00fc52940758412008403a416782ce083c4a8405180a2083c0d442bb9736292a0c8c191148d00e601c8a3c80ff01fc525405780ae28f20dbc1b714a108f611e8a5084b70aec525402d804200b20a9c15314790526522814914a504be522812f14a502ee05d8a3c806300c412d4009841200220edc52b03b6294a168c42f0e92294a145c545051501ae107806a858708245d18a52857308244728a52856f082437a42b386e60282037c06f05950aa61bb80a0854b1be400f429f8e6228f214ec30713850a3652684db0af629a42cf428b855e225c1d9419f8142021a06cccc701b101460cf80508513016c387401f803e28f20cfc20f033d0a0e529877d0bf506d60da8a528083010452940e381c6294a10bc21714a509f65be8a5280ef01dc529427b89be294a138c3d714a509be4538a5284d316dc52942658b22294a131c59b14a509862de8a52849b1b0c52941b98372294a123c47714a509161748a5282c30584529423f97b2294a11dc83d14a508e65c48a5284672e0452942318c6e294a116c7b314a501360268a52845717545294225950e294a111c9ff14a506be0d78a528443233c529421f90a6294a10ec53b14a5086626c8a52840b0bac52941fd878a294a0f8c89314a507be49d8a5283d30a9452941e793a6294a0f2c89514a5077e4ec8a5283bb21fc52941cb925a294a0e3c93714a507164ef8a52838724f452941c194a61df44438b34831f198c40e40878d4626f417d8b23039a07642288086823b0c44350811c8207253c0814015802a063a0dec4110b05005600a801906ad035e0de829e81a7034c1fe83ab01ae033c1ad41b7853a) (ReplayFast.packedGroup 6 0x19ea016c05f101e3664714802d133a08ac030808280bf28f4012847514861bdc0e5819d069a1d4433d805f084101fe520803f046901a6063819d039604ca014c0c7039606740e2813314a2001c063802911e600fc0e5819d055a291a014ca3d14a200a40678513198e009464782b518f622ec5218a410c061bc44518cdb0f122c4c6cc8009041228fc60481a31a0a03dc04c8bf31046115c1dc813100ce38a44ce402980d201fc51e8a5109b61ce4014859e80ff29440038a47007e031c0e5819d11e60ab2034ce93004a323c0678cc700160ad463d88bb1486290430186f11146031c2898cdb0f122c4c18e8a511bd201fc0cd820901ee0264360829700d2025c1958141000e028203fc0c7007e072c0ce807f148e036447982ac81b328f403f8dad1bd2033c063851319b600945218a410c0631ec6638c8f14a236640048209147e302468280f717e6208c15580dd045238a44de40999482180c6638d0505ce046203fc00714a1019e66d8513055603840a0403f818e00fc3288653039606741088238807f28f40128c8f019e331c00582b518f622ec5218a410c061bc445185ed01b20c740a886c10c9628fc4118c0917e638a473e80670412341401f8cdb052e144c15580650296264403f80e3147a192c51f8a510122195451e82c909b610740cb81630131038e6f482b3004e044203fca3d019e06740128a4314821bdc06382090396144c328865303ba044c66d8d050c9628fc4118c0917e6180c63d8cc7191e08a403d83251b5e36644d481b5046201fc2ba86eb121e213c3fd4067947a009464780cf198e002c15a8c7b1176290c52086030de2228c2f680d9063a0544360864b147e294471480c1083a03bc51e82770c9628fc41180251486290430180cf198e323c15a8c7b11761bc445185ed01b230245f981510182294407180671bd236b408a811b028205a40508cdb0959046e51e8a511c52031c0128c8f019e331c00582b518f622ec5218a410c061bc445185ed01b20c740a886c100ce36b4060864b147e09dc0718de9022a025c03a40ef807e03bc04882c91182038c32a82370132065a077c297018e29446f48069012e001c050814100e9038e20e853d01c5019603282ca81c728f41fe811a81c3336c2898007148e01ec12940cf818e29440108167000d031e3fc8a3c81370844104876a80b70b8c2a883e3076e026c10a4055963e020a020ce931cfa36b45238dff1bd2045401782871b3203bc03a4025842200943258511147d009651e802504fe29040ce824f0dfe1bf40f28a510082291c145851112de182a012ca3d0082291c0b68a5109f2067402a8a4d00b6292404883fd0412083439c859f167207e4321803b147e2464004860b01c6074c09781e5106a03e40f880250486078412282910306290421c81d680b701545268041148e29440ce81cb051a045c0e3823b0515015602a819d0082291c0e582ad11e6294414540558ff228f2020ca3d008229440638a4117fa0a540aa81f300aa15441234055947a010452880c7029e01541818a4109ca06341508a4907fa2ff40aa829503e6022c13f804706462d942188103147e06742cf800900b6256430540c7947a067452882d71492031c51e8a5105ae29240b680c10c96194c3288289147e090413c85511066167a063c2910412082c106876b16921ce43e589048083031c52884f902da00640208a3d0aa2034400e843507fa0a3452440c7947a072c3ee80c6808328f40ce816f0392010200eca3d033a034406a8435051a06ec2a082210756038406784848033007400c8a4d058a065a102ca3d033a2944320860b06222f9a063c2050396031a166c139026e0b3203ec20900fa0b8406d42cd833a2b92149c2bf14a2003c2cf423585260b3411a82110ed500d651e808b01da08440ed400f947a003c01a42e1947a0b243d3871c859b06745b642c3858e0a5c03481408583082437b82110bad0a0e10782828517083c14542b9841e0ba20ebc20f03ad08b6107822c836b083c0da4087841e021a0e1c20f0385023e107808e8293083c0a4412f841e04ba020c20f0081038e10780e280bb083c02e41a9841e06a215bc20f0599080e10782028227083c08940af841e02ba007c20f001d0ac610784d484fb083c13e427b841e09ea150c20f12e109be107826e84d3083c1344265841e0992131c20f04c509861078260849b083c126429f841e1af20dcc20f03710a3610789f8848f083c1234279841e28d2004c20f00110916107824482c3083c0b04117841e045a138c20f17d105be107816e84d7083c5a04255841e13a211fc20f135908ee107823a8467083c1194231841e08c211cc20f0d5108ae107861a844b083c59a404d841e0132111c20f045508861078224843f083c11141af841e06ba10ec20f04410866107821c842f083c10c4205841e26aa0fec20f0a2a294a0f8c20f177107be107820483d3083c2ce41e7841e16aa0f2c20f0eb105ce107817283c7083c0f841df841e07ba0eec20f1291076610781e883ab083c0f34127841e049a0e9c20f03c9073610781de8397083c0ee41c9841e072a0e3c20f038d071610789a08383083c0e2419d841e06720dfc20f0c5506ee10786288297052c17541a7998e336c28982d88347149c51e4199948e36bc0cc404b856223cc025419f9d26)))) (q (q (ReplayFast.packedGroup 6 0x28fc47982ad0182194c328827100020c5418b8043013900060128c8f198e002c15a803d1146068c0ad84dd083a099c19181f7063602c418e8621001a290c0db83431c52001c0188a3d004a067406381cb14a200a400a801911e60ab40068a43018200440008a3d0032031c118802903960674528801511e60ab4310800d04fe009452181b70ca619441388575122e06e451f821303a2062460580130a822a4404988910326061c11382a28003248c000820b03a100c61da808d013e198c2cb809d040e000454882a3030e248a003c4510f36336c0d38d05000e1b040204019947a294420e8015005209fc06381cb004a290c0ce81b7008e003400c8a51083a067406381cb0052005426e8025191e290c0d185ed0c961f2c2e9811d0d42243463e881902e61dac3d4803f114900660228031003228f40068a510052082c1bc86530182009452181730f2a00042cf80110315006651e800d14a200a410583790032059401886510ca60304012819d018e006c00b84dd148609c409a8189011a167c2a88aa70021011651f864b0f96174c08e86a1121a0ab415d881902e6280414e87a9011a08f401fc7170c4d00c651e8025033a031c0e58a510052005400c800d008e10740ad827f09ba290c15d829d0cc6063c53c8089015208040ff820b0b3e0de44a787ff0c46004407d810909ea092409685b90aaa084410180c8803328f40148047033a031c0e58a51002a01141058a3d0052294426e80c7039600d420e80cf033a2da40098093008e00641b380cb07fe09a4329803f1cfa366417e8cc7004a323c15a803d1146022c0fb831b016222b40f98de9001a11447498e2906f200c40e8800118160afc0b98541080606fc027830f103a336c0d381951a0a0ada022c2bb053a01ca01fca3d002600640068029008e067406381cb14a200540e2820b06f200c40e88001057e0a7450080ff0b0e194c49f826a803328f400680150052031c0e5819d14a2006416281c504160de45f38a0101fe161c329893f0fe209aa009ca3d0052011c5288035083a067406381cb002a056c13f84dd018a17941568a2d080a237c191825f03e6051c29a880702510036009800d0b3d00d651e80cf198e009464782b5033a031c0e58a510052005401e88a302b638a40058513157200d46f4803f19b61e24589831d00960004116873f121a17fc6cc8e7d147e068c15788ad034e047c04b8991008a00342cf4045947a36646f48a431352056c13f84dd1c52198c0c78a790c060824682811904b205044ce8083137a01342a084b7047e15546ff81851c0e01c44c283030089013651e84dd08c6118421480ab16ce1122025ca3d018e06740e5803f002a009452189a914a200a4067821102de2a4407680850096030432889230ece084c3758a3d1486011c60583790cc6063c0e8818b0cae1d4c58c404b947a033c014803f033a031c0e58211152203b404281e70aaa05bc0128a51002a056c01a84dd055a0aec4798c0b0cc60254104876b01b62a9c07a403f947a00a40ce80c70396294400a81c303be248c56b82bb008e0a7401f817303f2167a01fca3d14a2005406381cb038600a40ce81df15ae248c0e48435019e137411281db009a03b43dc8085011a01f401f831301fe0c640a1403f949a0afc00f845908aa00fc51e808b04122814108859f0c26124201fca3d149a0afc2ca8153017a167a00aca4714a2001c52380150606294200aca3d019e0674014803502b6291c52884f7083a09fc26e80c70396188c45280150182192c3298651147e077401f804717fe0644149833f06ce088c02f881f0f25005651e80cf033a00a401a8a4714a2031c0e58055148e294427b802514861894067819d005200d454c81c303be257c4ae80570f9628fc00a81890b3d005651e80cf033a00a401a8a51148e13dc06381cb009606f400a4057947a294401480c7039600940ce82170ae219e40ba80e70096196a02ac03f0096160c2088a51148e13dc09f8856807f294427b841d0052137406381cb033a167c0b2849705be123c2aa81e9096e2862016c79f00ad00a67148a3d019e144c0168029198e009464782b518f6290c520860311461bdc0ce8a510422082468280f70132175c35b8ae10d82336c14b8a3f18122fcc41182ab00ca052c0338074805b084451e8061147e00b4523840f004a290c05188231812033c6638c8f056a31ec52086031146031c1048d0515c21bdc07b819d01320a5c35b86c11b5e2b24037814b14a200fc181851319b600a473e8b0517e6040411480550be610740348de9055205042f58e29010d01566ff8e7d041a082c4818de91c520aa434f86a3132226f40a0805480d31c8c2cf4061804a290c520819d058100b60638a41041200fc0e58025148606740308a3d00fe00945218a41033a2944016830305822cfc1a2805f101e28f4528803f018e06740128a43148200b418182c100fe2cfc1a2827d00bd018651f808100c60524166826f14ca07742e2405f947a294426d8293080500b62a88a3d019e331c0128c8f056a31ec5218a410c06228c06382091a0a2b8437b80f7033a026414b86b70d8236b456482cb029601fc0518823036a26a42898cdb005239f401f806915a607340ea817104221b7c23a861318121fac5f9807b04a205042f5802d1486206409185d10e2a) (q (ReplayFast.packedGroup 6 0x6c40bf819d147e0ff448c87cb001e0844000801d1499006e51e8017004a003c004821100022934521819d004237ac00a8017004a323c66382b51412336c289800b001200f43c48b13063a0a5c360810505d6006c604819d0422009452187cb16d22904104876a803728f40048deb052e04145f98823002a144c663800f0422000473d8a4d004a323c0ce801b024e0a7c48983fd1d2638a44c88023033a049c0048913052e04140a082590c163662011c99d02f2299c03c805105323a9475387d50ec2128c0798367130a25a4682860b1b322da412c8c7b0249008651f825d03621f2c48c83fd02fe0084108819d004a290c51f801f0bae09b414d40219482007637b876b04da0dfc3cf86b1000a018c0bb81f502f613ec130817103ca154400e401f947a002451f8919042206740128a430f9603ac04883fd036202ec12e80a5001e1c0c0f2820507321e7c0f985810171006e120821b014217ac0f581791c520c0200bc211000229340ce865104e207c451e8025191e0054663851319b62fcc3258c09147e208c52487a3002e00f416c82b514121e24589800b063a1b046f58e29000239ec5268a430036082451e8001149a0844524864b147e09040ce824d0a5e095400483fd003e051433b82af04c5007e012864b0ca203045218767147a08440008a4d147e1544524824107fa0a7c52884f70122003c207820d03da242401181ab03e610cc02c80d280370f4c1758991014205044ce8179004e18845208c7b0c0601ec1048d04802f29841048d04802b0004526819d004200b400a864b0ca6194451f80af0481005651e8009041206740128a43003e203c0008a4d042201ac1198a3f0042103c2a88275002a0b741a58029160a2a8a00ac20f00ed003e0048211000229340128a43033a003c00f8209004201ac016880f002a003c0108001149a067432586530ca228fc158824c802b0ae41198a3f0481003e0128a43002a28f400781cb1492049c1f28025148637ac6ff8c8f198e0ad400589b70002293400d801715be1c440048e7b033a192c10e8e2917e628fc60481a3007a208c12b831b16260c7466d81a70d8218845208c7b04f612b47498297049a04140d4821b1a0a023a00ac0150f9628fc09e4015801e009452181e303a61d9c108819d0412126a007ca3d0002293400d80090422067452882030aaa092c0158015004a290c00787cb147e04f2015ca49051a045c0e38165124600ac0128a430f9609240518a3e80570824106809b14820aec11d81b2802b28f40128c8f198e0ad40008a4d042206745048cdb001626dc00d801715be1c440048e7b0c96194c3288e2917e6068c51f8c0904e207c401e833b034e208c6f5814d063a1b0463d850104120a5c682810505560bac16182c7132226740bc81cf0602014414f819e801f28f40128211033a290c52882090136126c5208155016d0026523800f147e192c004819d14a2082c10680150422003c51f80251486082409740158c222ef451e8a47002a00ac0188211033a003c51f864b004a290c3e580eb0aa20b8c5288001149a0a040198209025d00ce51e816509ee080c01981c912c225940a68444806728f404889fb090a07f40564031948e00ac2a882e3001e28fc1088001149a0094521819d14a208240e0812f044a0b444fd402b80560054004800f147e29440128a43035e0674381870503ca192c3058411148e13dc02d83030066215a015c19d001e28fc0128a43042208242eb4029947a00945218a510dee2904406859e801f28f40048015148e08440008a4d004a290c0ce8a5106060ff400784f717fe02441208551053e00a41b3802b041200c451e801501220ff45238211004a290c0ce80c10c42039407e8503148100c6309859f050a0b7c0af83210bc900ae5288a47001e00045268211002a090414f8551005213dc18182da801300545238a510012003c39c859e80530594095400994a2002451f40159b5e291c10880011cf629340128c8f148606745288a49039605bc14681170406336c1ed8e93086a071c491855509ee0c0c0168cc70a2600a415a85cf147e301c3e582a70f122c4c18e88d7002a00a451f819d14a229240e58a4700022934108828d038e045c491830302de13dc1018555086a071431a8a47035e182c20882e3059e043a00acd9906c6005451c85d70f5222942728a41005628943dd86950fae20e416a8171024238a402e8ea7051e260443380d70342109a016c001149a0844524828d038e067408b8923003e0a9410c4029947a06745288a490396291c0008a4d04220a34181816f09ee080c2aa8435038a37a40128c8f0052103c171810f04120574682806d003e29644518cc715c2041c0cc87d9028100a60128a43000229341088a49051a10d45238a5109ee0c0c00a8a3d000239ec5248daf148e29340e281cb14a208440ce816f09ee080c2aa828d0606103c21a82e3021e05740748de9041234140128c8f003e331c15a8a0915c2066404b85eb1486336c2eb806d1812041c71487d9133a05e40138aeb045e2fca00cccc7004a056200ac6f70185004e51e8a55004a290c528800500c6124c31380d5019a0344439803b086500460168a3c801b28f427281cb01160cfc0d6400791f20af40814001842228f452880cf005209fc0ce80c70396005401a80190372) (ReplayFast.packedGroup 4 0xabc1b381f3115a055c3c98003030222d405f88671a0a0432008ca3d001206740038a490396208c0128c8f002a331c00582b51412144c66d8211000229345f9803d0f122c4c18e828d038e045c6f48e7b0032029c3608e2915ae366422b810b012e26441048211000229340ce8117051a071c00481cb15ae366471480251486290437b860318f600546638e7b191e341404c85d7006e096460482c30035001651f81b10f9624640dc828301d600740128a43001228fc2e987cb03f6003c0ce86f7010209b40088005034a004a00eca41008e1dbc10280df0129006e192899d02f9001e51e8017001208440008a4d033a001c66d80150a26331c0128c8f0042301c15382d8800f006c1468271038e07bc00e8a3d00022934108819d0396080c2aa81fb004a290c00f8a3d0122003c13f8007041600e42f2401f94821bdc1278b05147a024400480251486294413a802302d62b4a00eca3d001206740008a4d04220a340e381ef039602440078025148628fc0d8801d1232290410280f08037005400b8025191e290c00d801f16d2082404c4023972a1052010c01500322da2003ca3d04fe2944048800f00120674093891307fa0ae40ec82050622082c0238006803f08440128a43033a28fc00e8a41003e08242eb401d947a00240128a4304ba))) (q (q (ReplayFast.packedGroup 3 0x74410f8641066202cc05a88c8800f28f404880030ca606740128a430e0a084400280091032048c024824f07fa1792002ca3d004a290c3828653001220640918049042206741278a3f09e209b4002809107fa03e2002c009147e0674329813702722b945244003947a003c0048211000229340128a43033a294400b80071492072c138820303f6155407f8005147a00946478015198e002c15a8a090a26336c00b8007033a08440008a4d149209c401e878916260c740fd828d038e05bc74981cb0406045c0e28de9001e002473d8a5101fe0044714827f0416011c2728ad706f2179419885f11b32024c045800d02c2) (ReplayFast.packedGroup 2 0x2c4c45680850116080c2aa816f1d2637a458281f9027604dc09c800f1cf62944714821f04b60ab432088f5082209d416c827315462b4c017816b0c22014c169400b947a000452680251486000c3828653001220640918049033a001c52481cb01fe084412780050bca099404281f914a229040a784e506f2)) (q (ReplayFast.packedGroup 1 0x194c0128a43033a002c51280070002293400a87050012206409180491492072c07f824f000a17941328d9905fa144c6478cc7056a282466d803d0f12) (ReplayFast.packedGroup 0 0x292c00082091489000651e82110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000000000040000010000000000000800480200000a8000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000040000010000000000000800480200000a8000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000000000040000010000000000000800480200000a8000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 53, 55, 77, 87, 90, 103, 156, 182, 234] 0x400000000000040000010000000000000800480200000a8000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
