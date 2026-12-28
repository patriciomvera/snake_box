import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf61cc1d833)) (.fork (leaf 0x15623c45883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd95ab248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e675282)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x124e42274)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1566a5290)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x128820)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14968b288)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xca58d240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xffdf825e)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd578)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023c440871)) (.fork (leaf 0x1a224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110619430)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdf5b736c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x144681286)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c651278)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12e8ac)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15d6b3564)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x138840)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xeadce252)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14ee9628c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd1d9c336)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140850)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x20220438861) (leaf 0x16c6d129c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11518d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10de14266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b1360)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14167b4f4)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbf57723a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d82a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x159eac556)) (leaf 0x2023f47d8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6d8cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe75c738c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14c69128a)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xce595242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe260)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x165ec4586)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 48 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1a625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x146685508)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8623e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13065927a)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfcdf23e2)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb6565234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1398c2)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15269d28e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13b66f4dc)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1328b4)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1736df2a0)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xea1942a845)) (.fork (leaf 0x19a2b44688b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ce12266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdb5af24a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142854)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf45e1258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x149862)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11762726c)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe65c5388)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14585a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x121812)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e6227c)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2582)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3345688d)) (.fork (leaf 0x16228448889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b434)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13d84a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfbdf025c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5568)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15069928c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x123896)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x106e06262)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x16fed829e)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x19e27c4780f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134838)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdd5b3364)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14267d4f8)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc157b2f4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12a64d276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf85e925a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc758e3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1298a2)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14d69328a)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x122894)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x103e00260)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb29a)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x148689288)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc8589310)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e8cc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xfedf625e)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb8569236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122e3e272)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x124898)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1418d2)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c264)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1776e72a2)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x20230440841)) (.fork (leaf 0x15a2444688b) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12581a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13f677282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x125643484)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1576a7290)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x149e8c288)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13466127c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1005f93f0)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14c8e8)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023f44087d)) (.fork (leaf 0x16224446889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110e1a432)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe05b924c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x144e82502)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d653278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfb5ef25c)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4566)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11de34270)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12a824)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14f69752c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd2d9e33a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x105e04406)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14f86e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb215c2a853)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10e615266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x141e7c4f6)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc05792f0)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12964b276)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15aeae292)) (leaf 0x2023f460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728e3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14ce9228a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcf597242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x102a03) (leaf 0x168eca29a)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 44 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1448d8)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc758730c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12f8ae)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x160eba572)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12b826)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1518f2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10d613266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x140e7a284)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11d80a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13b846)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1596ab292)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14be9028a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcd593242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd260)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1656c3584)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1a22c448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12789e)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x145e84506)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f88e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15eeb656a)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5563234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11fe38270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14785e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x150870)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xea1cc32863)) (.fork (leaf 0x14224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea19422825) (leaf 0x142e7e4fa)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11e88c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf95eb25a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15ceb2294)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe9dcc252)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14685c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd159b244)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13866927e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x131832)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14e86c)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 16 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe45c124e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x120890)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13365f27c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xff5f725e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x161ebc576)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a844)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1488e0)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd85a9248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13623445883) (leaf 0x152874)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc1c837)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x133836)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd9dac248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13ee76282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125643274)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1288a0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14968b514)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xffdf83ee)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14c868)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023e440879)) (.fork (leaf 0x14224446889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x144e82286)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfadee25c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15deb4294)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1388c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14f69728c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd259d338)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1408d0)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x16ced229c)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10de14426)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdcdb224a)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x141e7c284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbfd782ee)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x15a6ad292)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14c691520)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xced96242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x102dfe3fa)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x14d86a)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16626c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x144858)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130e5a27a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12f82e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x160eba296)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12163b272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd5da4346)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x108e0a264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x19224444809) (leaf 0x173ee02a0)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10ce12422)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1428d4)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x126e46274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf4de2258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1498e2)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668cb)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762744c)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe6dc6250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b68f28a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x121892)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e624c2)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x101dfc260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x1656c3298)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1a228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x111e1c268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12781e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145e84286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x11f80e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13d8ca)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfbdf03de)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15eeb6294)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb4d62234)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f637270)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xed5d3254)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x150e9a28c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd45a1246)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1706d929e)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x20238440861)) (.fork (leaf 0x12223c46889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x142e7e284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11e80c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13c848)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a8e4)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb0d5a2b2)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe95cb252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14d693524)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd0d9a244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x137e684ce)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1696cb594)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x63e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114621440)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xe3dc037e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148689510)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132e5e27c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xfedf63ea)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x161ebc296)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8d6a236)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12363f272)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x148860)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13d673282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1776e75cc)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xba15426845)) (.fork (leaf 0x19a2444688b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10c611266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13f6774ec)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c678c7)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe65c5250)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x149e8c516)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcbd9031e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1346614c0)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x130830)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x164ec2298)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11161b268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe05b9370)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x145683286)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc4581300)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12de54278)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5294)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e635270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x123816)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d280)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x106605262)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14f8ee)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x19e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10e615428)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdd5b324a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14267d284)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc0d7a2f2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf7de825a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x2023e470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac728e3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x129822)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14ce92522)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x122814)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x168eca592)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2644a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x147e88288)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e84c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1616bb296)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb7d68236)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12263d272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12b8a6)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x10c16f) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x124818)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619431843) (leaf 0x141852)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x19226444809) (leaf 0x176ee62a2)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10d613424)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14167b284)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13b8c6)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf5de4258)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x159eac292)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c678cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe75c7250)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14be9051e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcdd94242)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1025fd3f8)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x165ec4298)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13583a)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe25bd24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x146685286)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc658523e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12fe5827a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xfcdf225c)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14b866)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb5d64234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x139842)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1478de)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xd55a3246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x132834)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1508f0)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc35863)) (.fork (leaf 0x16224447889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdf5b724c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1438d6)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc2d7e23c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12e82c)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3294)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea5cd252)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1468dc)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xd1d9c244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1318b2)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e8ec)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba354668c5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe45c1380)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x148e8a512)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc9d8c240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f4bc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xff5f73ec)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1626bd296)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc256)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x155ea4290)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd8daa248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x10a60d418)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x15623445883) (leaf 0x1528f4)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c341be406980d201ac3d244fd960a2c6a27ccb7b072a2df2273cc0909cd13ce40b839e89e314e43d644eb85ea0e62274c7b70b320c1427044d789ae304a273c4d71821136626c87b289cb1be437b87c489c31bc43db44df8a7a14e226ec3ab0735136e253837c89b309c4404827289af30341d88c0e89ab12cc3db44d38f5e05940bd4147828e1ea2268c5fb0bfa1f12266c59f0f6d05fe0bf87ae82f705ec3d744c187361ee221ec1f303da0da202fc05f087a1eca24bc1fd092d05b60b5816502d205b43d683690ef214bc00084b306f112fe1c384a1098a12720c2c185100205fa25ec2a505420dea25dc1410f5112e62a584ff0ad912de2ab85590f8912d62f788470be512b62ff85f906f9048e3d783c902d2048c0bd449f8f62102c2ff85dc8933197424c449b8d1e1a243e244998cc20df224bc1f706d1016e02d8516890f1dbc3af839e88f30edc1cb44778b0a1bec3684471872e11be12f825d06d1095e3d182cb00be02ba12ac25704aa0da2235c23304720dea22dcc2b18750fc61f88a7a88b30fc453c445787e229da22ac3f114e9114e1f88a72817702ec4c7445181762632227c0bb1315113605d8988889702ec4c343d787ae2602219c3d712fd10c61eb897c885f0f5c4bd442d87ae25e21eec3dd12c510ae1ee896088530f744af442787ba2572212c3dd12b5108e1f7890088430fbc47f441f87de23f220ec3ef11f5106e1f088de87cf0f9c467440f87ce23321f4c3e911810fce1f488be87b722c41f983db114510061f9889e87ff1e7420740ef8f3603ba1fec59d0dd50fee17480bc87f3124424987c487ef160c37d86d2818303043d243f5951a167c54743f194de000453843eb8a7614f429f854106fa185c30c87c487cb04fc3d440f78f3e03d407b43e38e961bd2035c44b00d61eb21eec957070e25621ebc97512ee03d63d480f50f5a12d43db43d192ca1fcc4b343c79322264c1dec11f0f5102ee4c1838d130902e649580b91259002e005893d125624b41de800b07da0fbc49e80bb11e22404489800b127e246c49243bd920a1fb448340bb925a24ac47387e511d1002e1fa80bb07de240c1f688f507d623941f388d507a20f1c1eb83dd07c60ef40058c39186e2192005c00b10e50ef61de888087c70f8c44543dd87ba22621ebc3d711510f1e1e388b887a30f9446340bb87de0fb41f083e707d2245c48c8905120e240447888f311ce23a447088cf118202ec1ed83d11142228c44e88910386223a05dc8b1115622b405d83f087eb246c49443f387e622341bf888e87e70f4444843f188e61e921f7c8f7071623e21f6c3e107d6238a1f0c3ed07de0f841ed83d1116622d445688a11146227444881bb111d0fbe1f488c287db0f9c46843eb87d60fa41f288c487d70f9c46943e99176000c45e43e791920e0446543e5878e0f8445b43c787ae0f1c45343d787ba0f5c44b43dd87c60f7444443e387c60f9461b8c3510c50f96005887087c70ef443f43e1878e0f6c45243c787ae0f1c44a43d787ba0f5c44343dd87ba0f8461a8c3310c10f86005886e87bb0ef443e43db878e0f4444943c787ae0f1c44243d787ae0f6c6198c3110bd0f6e005886c87af0ef443d43d1878e220c1e883d7185e30b442d43d7801621a21e8c3bd10ed0f1e1e383d1186230bc42e43d1801621aa1e3c879077b1e7c43a400b8f36219a004c009104e002a1ddc009104a002a1d8c0091046002a1d6c0091042002a1cac0091036002a003c009100a002a002c0050faa001a1c6c0050fa6001a1c5c0050fa2001a001c0050f9e001a000c0010f9a000a1c3c0010f96000a1c0c0010f92000a1bfc0010f8e000a1bec7a10f3a1f021bdc79f0f361efa1bcc79d0f421ef21b4c79b0f3e1eea1b1c00b0f3200221a2c00b0f2a0022197c79300150cae3be800a86531d4400543278b56001a192c5a9000d0c5e2d380068613168c00343078b42001a182c57100050c0e2b7800285e315ac00542ef8982001a175c4bf000d0b7e25e800685b312ec00342b78972001a149c4b7000d0a3624c80028513125c001428788b2001a13dc457000d09de22a800684c7114c003426188a2001a12cc44f000d08f62268006842b10c40014213885a001a108c42b000d083e21480068413109c0034207884a001a0f4c423000d079e210800683cb107c00341e3883a001a0ecc41b000d075e2008002839f0ffc00141c387fa000a0ddc3fb000506e600383f9000906d600383f7000906ce00383f50009069600383f3000905d600383f10009056e00383ef0009040e00183ed0001040600183eb000103fe00183e9000103f600183e7000103ee00183e5000103ce00183e3000103b61ee800881cf0f6c00440e387ae0022070c3bd0011037e1c0800881ab0dfc00440cd86fa0022065c37b00110326178800881670bbc004409183ca001203cc1e3000901de0dd800080eb06e4000407383660022038c101000901be07f800480db03f4002406381f60012030c0e30001015e070800080a7037c000404f80ee0012023c075000901060398004804b01bc002402380da0012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x265a1f9c41d0cc6132c20783f308021c0a257c4af0f55149601c87a28a3f2d7c5ae851f16ba0b345af451f8d221eca176c6ad05da1e9226ec53b0a7e150429e86670b2a0df420a85ef0caa19ba238c7b9076e11c2201cb33166a18f420143e3800217042cc85728743000434e424f8f720eac29241ad8f7209341d584dd10020e8202ac38100b2093c02a404f8f6e07841f14047833e06b2011c04700460a5a012c025009e0a5a0c0c7af0ad61fec0c0451d8f56147c416851c87371ee41d088010735152e2a587a4873f0e7c3dc4397872e1ee2382c3a10f7114de29b87ac8a6714cc3d6451b8a361eaa28cc5190f5514d629a87ac8a6314c43d646f5800e15b2136c26d0f651bce00085728ddb0eb43aa46eb8dda1eda359c6f50f6d0ec61d887828ca71bac3db43d98de61eda1ddc3bb07b111761c5845c8ca319443d941bd800206f22f0c6530f65177e1ca86b28bbb17843d845d98bbe1ec2072c38701c909ae13587b284df09bc3d9427184e21eca13ac2750f650bce1ca82f284e709cc3d944c3871a130a2ebc38100a902b605687a2816b02d43d140af815e1e8a058c0b10f45087610e87b0804f0dfc013414382861ea210dc21b0f6107ae00281ea87070eb41c1413182621e9a095c12b0f4d01460018050824f049c3d3412d825a1e9a097c12f0f4d12761c3849c836f001c0db4225844a1ec2111c2230f61087e10f87b089db13b43d344f589ea1e9a28bc5d70f6113be27787a6890b17643d844838bba1ec2240c75b0f7111fe28b87aa817f02fc3d240bd817a1e921ccc3990f71060e0c187ae830b06143d7447d89061e9221ac381086910a623e87a4883f12143d2440d88fe1e921efc4810f49002600483de80771cfc2e486ce807300ec01c87b1081a1e9a1f4c429083e252c4a689431282246c3d180d30f4a24ac498891f07d219ae4828463120d107e20f892b0cd61e8c48d891f07d224140418906825304a43d34201840208141b442f985f20da2061c0c30f491c0e38188ae883f107c49a46dd8dba300a35ec6dd180119ae20f89368997132c46d46638d7a23aa2edc5db0f6116065f2874d17cd15a6570823b15c5159650c8543143514be3d5853d094a147a234cb330cc62cd203cc7b1043a01e410f442194aa067c529441b944e28a450c8a1b141a200c502441995c2180457144038cd61f121f7c52f0f59088611087b087db1d3c3db43e18f6208943ec8220809b013420c87a4857b1ecc12482bd04e906ae256858106f905160a287a882130dc40848342834f13142648378833f067c0d381ab0f51069e2b287a4833f1ebc0cf81a70f5a15a43d243dd8f5e06342b5417d8f5e06340be83d782d605a41b443d186fe100a063c7b10b661cbc2f040778f56147c41b851a80c3018403b836881831eb4258853d0a6502ee312862106f102e63d280c10fc6031a05bc2a3053e1f0a005c3d10e0a02ec1eb83e712e60f74210841b00160f841f683ef12a625044aa8905123602dc482894111ae025c3d140b791be23cc05c8907120a250c4a088e711d202dc23487a48173240447788ff122a249405c89388837106c487891b1245108648d8421124a24ec00589548e0b0f1c4ce43d1936226bc382899f07a22682382c3e712de10cc228842b878e266a1f3c42b0e0a107c49d83e70842249a382c951083e24d4495892d129e250c3f78940883f0f9c48d892287d30f6c48543e787b6106c48843db883e1c1438383e707d21c0c1ed470789962372382c6bd11d91c0e38187a511561064456470391560134456470194c2001c53146f19536001454e46ef9552174455546e98dd21e945b782ed16d91ba65b686ad16dd1b9e3738bdf0e822f72373c7b10dce2f743a18bde8dcf1e9c5ee836717bd1b765ff85c917f91b6e60d83bb1839108e61180091849108620d891508461af41f688f08837108436d84cb08351b6e35e88ee8997235c3d588d900be1e8a1e3c991078e1ebc265899287eb0fd43db46bf8956145a35ec8e700d223a20a0cadb15de2bc45708ae315aa204c566413f8f66092c0e2827480db1ea409f806d02811ac61be86a787160dea34ec1df040206f22c0c5810bc119f62e48757074119c629f853d095919be30687c48ccf17ac2fa84150caa0df430287c48cbf17d42f78307082a0df232ac6030ca9197628e87aa8cb712ac28e432d97860cb45e246558c120df2327c7310e5119362d9864b8e5e1ca2122c2450c021ec2324c6d310861b52130c7a504c20a1c23f46438c9a1eca28ac5150f551906123824106f518f65998b350a0219c43d9439d873a1ee231dc7a702260d5409546398d761af41bc44c7877a131c3d745c98eda1eaa1a8c34706a21f0a2e1c5c30b920de2026c04d0f5118be042808706d1186618082ff06d1185e1a483530f8509663d2848104b211f22fcc64f0f6517ce5e186ff1789172e336867306f916b641886868b571ebc0d085a9820a061226ec24d09b9169e34e86a70f8916962db83788b4730141dc8c068b431fd40a1402980521e8a2cfc6c30d820de22c8c5b90bb116264e689e28ae3110429a40c5818a1e922b7c6550f6515ae0be87ae8a9b1bbc42386f28a9708f413184828a732fb41d68bee8a531ffc0be45278f5e0674269452585ea0e82286c5b10d0d140659982a7166901ae5e18bc50e16)) (q (ReplayFast.packedGroup 6 0x1bca0ffc20303fe0da2423c7af031a04140bf482994fa162c53f42d196ba0b445af48178322062c3e1448190b21202171c2ed05c612d420a87a48ec31d84380876d16aa1dbc22c88168a8314ec2a045e190521762130c2610bc1211625486fd0d991f363d6853d0f99031e3d88587018d210e25587a68cb706343d381930cb61eaa41fc05f015d03663d58193031a197425287a681af250c4a080d701b20dea41dc2d90cb915062a087c490632cac5a0482794fa075453f48258f5e0684411c11d02f520860f481d90819164e256837d0b2617d240dc5830905081e277820709e9205e3be8b950ffe20465d3880997762f2a402c59d0e9617d23ffc7190dd2135c35e842b09ce108a2d5c5ab0f5d1fee0f38211081916ae0c685aa8b2f165c2bd86bb0de51fe629f837c8fef080c0ff83d68feb176c41f84828fe710e421a47f18d9e0b6436b4407880e0f423f7c7b10e5e1fb62c387e5890a08242ee47e38e5e1ad43c847d9869e04223eac7af0316066c0c2427788fe09dc32e47d38c1e182c3e247918e2e1e722c6c7910f5907562c681d50f650fb61f683710bd50c7e188831f0e0915fe2bf83e28fa3083c27647cf8f620d5401b821c8f9b12c429b415982ca05623e5c06900ca10a23e4c7a702561fc409847c78f660744150827480f31e9c03c869b0255163e2c286cc81b7037406d87c2821f043c1b445778aee163c37947c185c6020415c47bf84b20f7c10887168a9b15343db45478882151c29841e1837a0e840f085ea8f7b10241e846c58d8a1eda3ddc38d09791ed63d984390ed61bc63d985870de11e861f683710f3d137e3d684b109bd1e7e1be84ad0b2a17d23cec6d70daa160c3cdc4a906f90c5e36a83170d9d1a4e345869309c91e6625485188f2f1adc35c83788f2b15ec37947938f5a1e443db41ab83561ec23c8c4410a7e1e0e27888390a690be62bc83e2830f1adc17c41598116061a0a9c15302b212f238bc6fb0dfa0df22d0c7a90b4212ea17cc57d07c50bde17b82f8820f07140de40898056022408380268e1303ac097405380ae014c1cb4707839206f2381c149029a12f2093c1270fee04a234dc149029a0dea04ac09505c60ae20c3c19d031a04140c34695805a048401342d185a21a6c3d942cd8d2a1a4416687b28d2b1a543d8470196822d0c2808b2716122c4a378c7b30d1a17e222bcb8f16c6115a377cb3916991b9e2188b288dbb2c3c59446db961e2c8a358cae715f91abe55e8ad08d5b2af456b445388a61bba34eca1f146919be50f8a3a8ccf27d4504466393ea283a216c42d13c50f1e1e389be8c7b26944df456d878e26e22a4c9a5137113fe25c8717167512e62188709164910c62188707162110c6210870315fd108620e870115d110761fa86f115a50fd61fa841d0862108454243f587ea2afa20ec4b9083a1b9c52544b989721b6c51b44b989721ab451044b988961a74505444b889619bc4fb444b885a199c4f2442d8802112c4e744118aae001c25c84ff095a15242b64401878e10b44dd43c7884a0f1c4d343d58aae001c25c4247848e181c30882410d6106c63578410835f06c40d740f187aa03c21edc3db126210043318948884b0f6c212863d126514e629c86dc8e331c6436e478197822f423bfcbc1179d1df65df8bce8ee72e5c5d6476f972e2eaa3b6cb5909951d865988b468eb72cbc5a3475996622d123abcb2f16891d565828b1c8ea72c1c58d475195ba2bca3a7cadf15e51d3656f8af48e8f115456443f1947e0fc23a1ca4107e11ce650b8a2a8e6f28545154733942e28b2228c9ed1401002e00589da8867002c4ec43db88660f6c486443392122482211cc15084510ae60a8c1887cf0f9c4e1440f87ce2702005c3e7001627121f4c40f13510f9e399842b08a210cc1f483e712e11cce20789ac8e57103c4d54423982e108a26bcc0b09ad1b765fc86dc8d7b2fdc35e453997b614e238ccbd90a7115ce5eb85728dd32f542b944cb96d6132a22ccb6908b113e65b384f90dd22dd227cc4f917051c5e5908709961a1c1e57d870395ca1c0656786f187ea2aea22aca8b08a9113e544844e889b2a1c22646ef950610c21fac4210dde1bc454083f515211bc63788a9e8ddf1bbc55643f194a20fc2217ca4f085d109e526842688a7292420e44218dce114c3808a470842295a380c70114c91b9e51986db943a1ab6503869d93e619be4f086679396112e4db842d878e268a212c94708010f1e33183c7089610b44b4894508490f1e1e389948cc724bc31ec90912390fce44e83f288b7226c1f9442388b6108c36d8c208847108c614445b88b618f436d8c1e8c7b108c61345398a722fac3738be28a7314e45f945738ae62fa43738be08ae714e45f844cb89961ba45bc44cb89f22e1a22cc4590dd22dda22cc4f91709115e22b86e916e5115e27c8b8088ab115422b83f51531115e3788aa688ab1bbc55a444f889e11541fa8a9688ab1bc4552444f8dde2aca226c44d089e0fd454a444f8de22a8a226c6ef156110c6218844d07ea2a4a226c6f1154110c63778aae87e30fc4218842114bd10c63808a6c885f1164217842114b910be3808a6a884f115c213842114b5109e3808a68883b115420e842114b110763808a66881f103c22783e912da10c2207c3c713311006200844d085e109c4b54401878e) (q (ReplayFast.packedGroup 6 0xd741ab87c291ef032c3e148f583d20df2479c619037923c62c387b08b5b1a1c2d6817f011a1e8a477cb5508b123b608d875f8092009a30fc365077512063dc861f0ebe142424048df8e2e12a4368461d8946127207ec0fd0c3a166c46f48eb8ef21eda3eec09306f11c5617d82fd06d114563d5851508fd0b963d5855b0956145438a40ff85ca0ae2049c0ff01f6141425f408f811e024c1b4408381061e8a062c7a501861f7406248e98eda1dba470cab9158122ee45d88e10f85239e59e870f914a2d4427c46478e1e2f120b0c9c702c22722322c6450c8e1b3a472c2eb06f9238e00e801b01ae1e8a470cae1048a2b8a46fc6390afa1bca45dcae315c2090c409c4190f611bbe570881315c516f637784568b4b16f42d2439f8f720e6440c839e8f1f1ea408e88ba879b0f343c787ae91bb1e94354842891b71e9c09887db025d0ff63a583fc91b304340888368907b12ac39886ce8a2b20f428a48d78f5a280c2b28a0d144510963d1891b08492356374881191462042469c6a90f492346314862b06f1233e315844708692336092800d03fa00b446148cb805a087220dca290836280c50648c983061fa40bd48c78e2e0f62462c1df04961c1a461c3690c5e009a460c08f0bad153e50c854f1435201e3d3818d0255087e3d88221100e087a2ebc0650bad22be03d807d06d11c2e19887b706f61c2c45748bf858e1f0a45ec8a3174d22ee1b883e48fcf201c13844678dfe1eda232c46708ca0de20e8c7b303a21f8205fc0bd0fce02fa45cc2cd0d1a09c245bc4af0d99202e14c880b052d07560ea858b0f611f863d982750fc209ba02fc05f0f4522d63d38355116120d636888350dad22ce00182af06f522c601b8128915f000c1be48ad8b361bca455c0c106f922162db87948a6f0b34346826c88c7067c29b40838106118c3d247e5959a2bac576841915721aba192c5dd0fca0c92285c7b10b0e1cbc2ee87ef064b0c941be41678a16059c3d64041815e010405848738f5e0f3c045887288f31ee40b284788493092404582e1110922a6094806f025521be3d283df105e107a067c0cf01a21f0a275c7b9075613aa212c3db084a034c4954829882e1ef240ac57b0075203e3d8821b101e088a135c7b304d620541364581871a0df2168c58105a220a45788b0315d621ba1f4c827136a1ea43d389a110ba0fa44de89d08ec3160416888290ec11ffe2c087fe8edb0b443b6445790520b4422b44f985a213e2395c8270e55114e28f845287eb209c28f83f307ea2b5a226c51f0899113e28f844e8e8f147c3a3440f904e103a453c82707d10f1e1f98827078d0f9e41383e688630fcc28f882708622c8a20ec8270a3e0fcc20e44b987e6147c41384b888430fcc413851f08422bf22b6c3f3104e15b2216c82707e610b2200c82707e61002212c82707e610921edc82707e60f6a225c82707e6112c507445180161142373c8270a3e0fcc37347198b021c6229cc5810a7115ce2c085728dd31604374477390521dca3b7c8290edd1166168845889970b445ad84ca914b20a45c948a390522e52450c11702360da22a8c41b13de27e22a7c5510a9e0df2123c7b706fa1c5c2ca84e082271e9c0c681130251080e2cc820284732b841238ae280671ec411c80330445017e02f87aa913f07d40fd836890671ecc5858501106522763d7811d113706740c1471397861c4c5e2489987e6209c4da842c912f0b341608686846b08d411b87c2880b104c20283d0912b14c441e83ee8b6b16bc2da83788a17142c3d548938a7e1104299488f8b661ca2219c57d0d9d002e4138433112626cc448888f0015224e207800a912321744cf482997121b145c5482792ca12bc4b345818b021eda1f9c3f30f45147e41388290f610b463d1851f05a21ec2447c3e907cd223622f844508691f1e3d7807f0342211a38ac19308b611fa01fc1110f3900a601f8029004d1c4e38a871306f90b1616282cf0f851c260a487088b570b5c15c40b58f5e01fc2d5402590be1f1c1bd40238046009405a488b80d2112414b488985da1a9414e40d39286034c4a0487790ee0f62443c0450d521e92442c2bf0571220e3d2888188be11841bc44bf86f2167c25984be90ff029c050826c8f3b00ac013420f83ca083c20641c3838606ec21441e388fa078c21447778f620df43ce8583064e1772240c7b90eee120243ec029007a009a43dc2e105da12b4171879e8f331eac29e87988e8b1eac29e84a90cb90ca63db874506521aca43cc02f004d21de183865290eb123424587c484c308f413048738f5e0634089817e90e310543d481a10f49206e3d884ad10360df2437cb010ec32c64595876090db1ec4256837d0b0617722f0c5e10bb9208e3d7819d104521ae5e68baf176d15d62ba86f2847b098c11e840c82bf271c0af89c890d326d42a4486782721f22432c7ab0a7e10ec28d4863875e0eea419cb130ce32c9c59e451b8f561464419851a8ae31eb425686710ae10f6e48d83da9087017434d445b831a210c3d543f388b600e41f944fb938e13ec4e448618f4e041442d485f8f66017415284d890bb271c0a889c885672ccc1598b3490b71e9c1bd869b00621f2206cc7ab0f4e064c06c84a505be13d242cc42b0845212e4f889f88bf306840bf45cb9666172c59a427b8ade09ec2fc42038af2) (ReplayFast.packedGroup 6 0x22ce0d281b512bd172e5998b35056622cc2e5496382ea06cc4af41158b0a0452183c3071055258630882e292bf1edc38b86b30a9a1654258837c92bb1de41fe495387160df249dc41710dd244e4a9837c831306243d748f78b1a0df2472cb3305562cd2329c7b70ca60de2408c4ad1021237e1d383ba90b31b0417c482b8be220ac2fa41898312066c0c142298c0e0df2110c61b0d461a1a017c7b1005e009c1148220904f16f41f986bd8a022c22027c4cd0f6e138441c804e8c0b14fc29e85410c0a0df2273c5730a721af426b84e710b11d4e23783a08e1b1edc5d78bb70e19147e35e84e68167087411080b311ed13fe12185f488a30e8c1d387c2884b2394212425184a211443a9445788a2244a1f9c25111ca24ec46f84570a3e0fcc41384ff16990b46128845105a1226649d88e511311d8622887608fff11443ff46b184a21ac21fac93b11ca237c1fa475584a21d5227ec25109f90f1e47283c688630944472893b11be10c225cc2511276239446f84b88adb23942b6442d91ca24ec216440191ca10021edc8e507b5162649d8588889724ec472844a801724ec00589eb14011b9e128893b11ca237c37344d788a2135a273c45109cd256e1288b0092b324ec4f449579276279a4aac2511605254e2ca879f105617c2329c59f0966194a4a8c6ab129f105c2f5494d8f720e8c1d9870492971edc3bc86b50b3a1aca3fcc53d0ff1108607480e4883b24ec12888e5083a1ac42d18420916f00dc0564857800e1f0a368c4af0da2215c45b49498e8204aa458c72f0f621d0439888b10f4d104e0a98144880f104c203466f8cce19bc21349458f4e00dc4a2480d901a086a4a3c7b106f611ac0df8222928b1e9c074893f86c204a249ec73112490b9e24b891680130b9c00449298b0e24a241dc7b106c2086a2d1c6ef1599114622887b7180a1dec60344518b461eb220dc93b13d211420aaca130835054e0a98155016d150e177883a82e3150c0b887ac8217042c3d4493b93ba059c4ef45518f5a28145088550903b1ee440e83968b8f22f45dd45c18b82171c1bc48cb8596232a08ac6fb0dad043e08a810e92731abc49bc69d08a524d636d85bc82df28640b78a1a926703ac09649078b8a17da379c37911a21bca482c42511cb241404189068a1f27ec50688e482cf059c28787ae8bef1aa42fb493189f22b622dcc5b90b7e0de2497c72f0dad207640e839c8ca31ecc32188530ca124a63d9868d0add249e2248658924b2144394484989c221241ec4581855e19b42c0464195c21904571492395de05045708ae312162b04303854f084e288c51c492195c223264648ae28a8b1514261491f8cce1a7422987738d5a1dca213c8df084d114e46f8452885f237c217474391be1d0a1f8c8df07e1107646f841c8843237c21048ff809a17c22c0c58106f51d063a088ff0f6124760ed81bc92330b2c3d9491785ee0d341a14915809a012444385ee92272ebc3db846517761e043ff85f31795210e13a8271039a210a488c3a50752220a0b1c03102c6201a487c3a9077524363d783c9104521c618b82ef06f9204625a88710f3d1d4e5608adb02821d345818753162e1d5c59588e916821df447788110ffd22763d380370225212e513841b0aca212a26ac3b709aa1eb2294c7a5009602e2231c17f0a52118a411c7af113a1fa44114503938e140c4e4490b95c2184457148e5944a27bc3334855840e239427a46eb8f6e194c42a86ea8e1b2f1c2f9470b97862f14386870a92031a344804909859a1a343e74903800a0df2480c6a30a1922fe16988be893b12cc24e48ff86ce1cc43d348fd831a1e9c3b582e491bf29140cc8a4287cf0f9c4da89bc84a32be457b82510c4e1eca385cbc30e162f12452c74b0f6d228e25585870d9b1b3442a86ce8b1f1dac29f853d0e2e163c1be4495891e12541be48418892078a15dc2b905860aec3e146578da2210436a429580d2133432b82e90529143e28787aa9107053c0a587c29007268431e87a713a2274c42e89b30a9114a63d7852902fd1fae3bd86528f77067c0ce853482bb2cf459f8469163e1b6a0aac15502ba12f23b9caeb0ad21f9239cc7af0ad61fac0c147338e721ccc50c8a1b142228144018a028edf1c541d5839a86571b3c19586d28cd71e94495866b07b51db610881e7083d162e3c887170b9220dc3b586d307ee162c1be87bb04e9151e37187ad09ca1c5c37285468e131db438444cb89961c22226c4cb0edd109e213844c881f103c4ea43e787ce275a384c8a30ee511964518ba888ab119459c8b52889f113c28f84551595156e2278ac689f3113c562446589f2229222ccb5708b1066623281990f4511963d3855b0f55023623287af011a05fc0d0888289d305d446f40d9831a0362182c3050b3213a441c86b281fb040407e43fd87fa1eda22dc7090f4d064e0c6819308b613d2449c8930f59080e2d7820291f706340c9845b09dd072e0e287b103961cbc2ee42e385c20b8a2cbc5b90b2d15fe35b857e82b30f2c0ac42f98c420be234ac1fd0d29024e08180929193181c32086110b011c2e199870a8feb23243d7403f810e00fa21fc507086e10fc21a45538fea1ec20c3c621030d0ef60b383bd0aa605ea31ec72b0c7923e60cf85630309225644a87ac8b9b173c2e6837886bb161c397848486af)))) (q (q (ReplayFast.packedGroup 6 0x42c3db87a50f4600dc0c689090f9224e406684af0f5e1e8c0c687b1006e1eac1b087b9100205a40b3810b114a1dac18983210b8a00bc35487a9108e16b40a580870d1e0b343c3846f1076187c26e8705129a1464073805f0f860324056402f82d205ac3d8843d005e0f5c1f4c46f0c9909463dc87af008e20040b4816b0f622c7c1f48251113e25e43d1425194621eac4f787b90f5e0594501880117ea2c7c212880312ae27e446b8a39084e09421f4c7b90f5e059440081670f5627bc5188bf514061e94335880312ae27e446b8a39084e09443b587b70d6a1e9c08587b90f5e1ec438d867f0d0a04543d1808b058200dc0c688f9107e02c42c68799092a0fa2238cab90ee61ec21f4c37d082a21ba128cab91342229c1f3841b12b227f439983f10e8e15945088a27147a10bc27c8ac115b61d340a089550eaa1edc2f98b990f622ebc5e98b490ec2256c2c4891e808f1e9c08587b9079a011c46f87a2808f1ee41e687a702162fd43d787b107d2255c3d18037031a0f743fa8739010a021c04182510f92251438a813908e2011a128c7ab0f4a26843d387af0f4606343d88ab91462229c1f3895913de27f44fc8155147a10bc27c8b490e361c84085841b0e660fc43a38baf0f6e2c7c5e98b990ed617cc4b687a9033a04e446b88db147212bc21386cf0c8a18dc12849398272011a2c4c9a10f4e1ea44da885d0b1124263d3818d064d1f963d7862f07b91bbe4ad86ef0fc9237e3d7808b07b9232656a87a0911b250c06e8940905b25d43d242ab96662cd415582b10f8501ce566841900e50c9e3d38037127d0c1e1938306905728f421748238f6200dc4a84809884a15223ffc9d112ad089e113821c805f021c01747db887208ca3d0caeb12b51e7601b88068f270e3424a4227844e086a3c0c3f90e2d08ae115822d07c116262a48588805f1ec40f9802e8ed300e401b84848ea704e409542338a0e22320f5c23303d5094659a8b0904a112a625886fd095214f4261472595b21d3427e8ab9163e2b041288ad516662cd4168867315c22b643a684fd15721ec458f8ac104a22b5415988c905a11b062c489fa8d7f1624333437596662cd415983748b0324e435843778d3a114c35789210d610dd63398580835f199c49b40ed8b0e24ba023c0ed114a011a039cad505a1011e066807306ea011c0d783768d7b2edc5898ba3164e239a34aca39084d088e11187b08c9b077c0de4223844a1f6c111461d8efa22f440487fe8af31ad4326415d962a2c9c0ae86bd167902ce3c580b28aeb065409545258966187227fc04500fa1a52101c6c10405139e3b587e2897f129428e447f8ea60da205fc25b0582022c15c406780ce02fa19fc7690eca1f1215acbbb0f02139a0f0c5870e5e1dac36740b38d7e1edc3d18339066a0cf419f833b114a1ebc05987a7031a1ea40f087c70f5a1e9448485c5097e211c1ee88f90f5604f40b381690f261e7415a83d708de05d40de847e897f022c041896c88ff1edc35a8717009d0be635786b085ab15e445642b58d520b520f0c7af02ca208a04ac25b05820252059c7ab0ed61afc3d7833f0f460cec15a87f50f5605943d681690f0e1e144be87230e3a1c9c39287890f6e0ce419a833d114a21943d4836f06e202cc35484dd05aa146c06c843903c102ce3d787f502ca1eb443287ab02d21edc3d2807f0f8e06143ea81990322036417c865d08fe081c277843906fa163c29285950aea12fc1bf840908de253405941e1830a021c317846f0002078420b84be85f31eac25542d586e20b5420a84b50c2212b41f042d586fa1e842ca83e10c0e20aa15ac97d0e461c943c487af0d7e1edc3d18339067a0cec45282b50b921ea40ce813d03421eb43d2839f0d520be40b487ab105a223446f84bf06fe105c0f083d6856b03b40cf87870f0a25f4391871d0e4e1c943c487af0d7e1edc3d18339066a0cf419d88a50f520dac1b8819d027a06840cd87ad0f4a1aa427f816902e605dc3d5809309ba146c21c897f056a237c4a682f9110225cc34383a705aa0eea27fc7af0f5206843d283710d5206743d687b703360dac076819f0f0e1e144be87230e3a1c9c39287890d7e1e8c19c8335067a0cec452839f0f56024c26e851b087213fa17cc16900020be41eb88cd0f61237e12e846f06fe233425f82f90f610ad612d894d05760ad416b88df0f8525f63c483390676059c4be85c9073d25f619f87a30676059c3fa80ed033e1c8c38e87270e4a1e243d786bf0f6e0ce419a833d114a1eac4be87ad0a0a141c1cf87a906d60dc40d0819b0f4a13fe354897f074e0e8c3e1897305f216643d884ff07c125ce1bc8881082e1ef44b983d092ff1e9435481150956061c36a837911021bf4202841704b20df24bec7a30676059c41187a892f71414283837892a31ec4160821c8e1b161436c46bf8f121ee22e1c5c312a112e63d5876b0d7d05c650c8171143511a63d286ab089211f21f9c3f309722c7c23485bc89cf2ebc5d2870d176e139a49acb1f12691f4e57087d315c525e612d82c10f81139e5e684e68c87161c3214977833e1fd24b8c9710f5525d606780b892e7149405949718ed612ac28a48b3907222ca4b7c417017525b62e286a90d0d25764ae87b692d70f5c1cb49698fde1f8a4b3c0f5095e03924b2c2b306f60abe59982af1669) (ReplayFast.packedGroup 6 0x2502292c7a10a4a242c357854f126d06be3d589ef0aca06ba19dc33b005d13a655b84e88a431edc3bc859d0dd5145e5968b4089d31ab420c87a088cf2f0c2338bc489af1ecc1658842801f004400788cc889f1d0c22743f187e2113a24dc7430e8d12061f887468857135c215441b92aa1d52207c95516310f9e4aa8b168783103c4ac43b987ce2562197c9d312ad0c163db877b07721eb204ac3cb01290b5e3b787b885ab232c3d8416382c61e9a0b6c1b309d1057618287b682b306642ae41118c4a1f6a085c3c10215011e35c804681df12bc07740d782ba20ca002c9431282001406b402f8f1600ba07ec7b709662572044c41b0a1d00be01787a70f5203f43d1808902da1ebc0ce818d020a056405a8111030905b63c487b8811300bc3d6808909021eaa088c7a50106126a044c7b7005e1e9c3d787a3031a03f43d48105016a1e940888088827b1cbc2c386ce82231eb4224877908c2020c22f859f11f20f3416a81810966059c1f74089805e1eb43d387a30f5202d43d284490f6e1de43d7818d01fa041424d83cb0116237c42388f902ce1eac09c858d112a14d43f984b30a7616e416b80fd005e1eb43d387a30f5202d43d284490f5e041424d83cb0f56237c0b387f30f6e1de40c6808b11f22254259858d108e04f4452811102da022411342d789ce1cbc2c386b505ae1dac0f186d70d2e1a6419784e489371a34352864489331764426851687fb1eb425985050a6503f607e87890f7103f607e87b10f4e1ebc3d481050f6e00bc45283cb0f4606340ac808b006e02d446f81850f5a1e940b4816b0f56067c09c813d0ef2112444f8895100e230c25987410d6a000449286a511021f6c350423b8d462012113c59d0b8503f611387a70f461ebc3d480fd033a04140b283cd0fe9089e3c487b881fb1e243db86b50f56214401787ad0f4e1ee43d487a3016a1e9422487af031a1edc3bc8105044e020c47c8895096603f444042278f4e1ee43d487a3016a1e943d687db10a21e143c3868f005e112435287b70ef21ec4322889707fa1a243d680b50f4a112435287b1006e1ebc0c687b70ef2041445287df044e1d041b089250ed603f4350819f0ac2091c27281ed10921b5c11180f50a4218dc11d814707620544376849a87fb20142ce83fd0eda196425884988d431eb444a842909661a760eb83788d1f0f343dc467f87560e7a16ac5b905aa0de233dc6a51102191233cc48b09c919ae0f6864c8c8b2144343412f91ca215c201412d825e1f5c09645538072154a2bac80312ad1496576895a83df0f2c0f7410d8f4e063408689448837106c51145238f5226d442e841c88e3227c43c43d3928625043c980d684c3098433c825885af1cbc2c386b5060d0b0e16b87c2805f1e2c017410b86be0e9c1618197077500be3db86b50f4e1e8c3d7810b011600bc3d583d30f52041442381390b761e9c0c6872f0b0e19ec18340898b761fdc0f7868d01120fa40bfc76b12d104463d387af031a044401587c9127205fa22bc7f90a46148443b44538b1a1f341be442f8e5e161c25186d8866720bc06041738f4e04140b9886682171e2c01787b7114a109c3d787890f720ccc0b283cd0f4e042c3d4819d0fea1e8a20dc56514090cce3c487b9079a1ebc01785bb0d1a1edc3d587a7114a1eb420d87a3031a1ea43e381050f4a080c4b686a9011a16b43618505093a04e4199888e884f1cbc212c6b512490cce2578741025d0cc65e18bc500d60ccc19886a688371eac3c487b9079a1ebc01785bb0d1a1e9c085871b0e421e8c0c687a90f8e1e9435485ad0272161c183c7a70ed20b86128876a800b001424a42518f9204c425786ce848f1ebc3fa8185010e0f5a033c0670f4908ae3db8595060e1aca017c789005d06e63db86fb0b2a1aca0c1c79b0c9100be3c587b9005e1eb43d781650f4e1e8c1e68183020a1ea20c1c7af031a060c0ce87a8834b06e40d281b5048d00be3c5802e83f7052c2ba41f588ca2eea0f7c2e103de02fa0aac5410d421372017c7890f5e1ee40aa83cb005e1ec43db87a7114a1ad43d1808b031a17143948741104607ec0fa83d703021ea2114cae10c162b8a0aac7b90f4e1e8c0aa80b50f5105563dc8b1f0f5627bc2b28bf504a21e8c3d387b106c208ac56683cd0f5e063401b85c516922ae44d088a707ce106c4ac89fd0e6628c41f8874717a61e94495866b0d521ea4114880312362174082816512ae1f244548a0313f204e40a6896502aa235c2d689b50b1228f451c82cd0cce10bc213883b0d3a13e4560845315b2050423886af0e9a25544ad875516321d5c5958b4111de132c22b870f02ba1ac420e8ae30482035a1f4c16b02d20f5c38a83e884a32d240178bf50f722ae44d088a707ce106c4ac89ef13fa1ccc51883f10e8e1ebc3d58565175e1edc58f88a517a62e6435a85f3124a1d0412881651002280c5088a27147a10bc27c87a3084a08ac4018acd12ae2b644fc874d11ae283451c8923084e255456087550ec2256c23884530d3a16243334251805e22943db86b5124a1d043dc87b1079a08a63d787a70f521e8c073c105006e06343a987f4808f1414292402f8f721ebc3d887a7008e05ac0b4825106c200bc44f88230f4500be3d387b9005e1e8c05a87a8819b2b84571890b045100be3d387b104a21ee43d7804702ca)) (q (ReplayFast.packedGroup 6 0x12bc0cc803909c604a2044c9050e5626f43ff89fb089602243d541fb83f61e9a040c2bf01010ffe3d28717023210541ef412f825e2cca096c12d0f4d0fb655b860287d31ecc31287b4879f16643ca415f8f5610e44b84157938e27243d4815f02ad0bb625e87e085330a6417685ea86bf1e9c25e870312650d461af8862868f150430a83ea86771ec439f86ec80fb01f401343358f96015211bc347046e0f82178c47706f90b7e21c84b885b313ec281837c85a31fb43d841db8ed6076a161c4490f590aee3d584a509ea0b7c28e42b58e2e1b5408a84da844b08d41a882248513215436a41db8e7e228a0d8c11d079e0d0a0abc15706f502ce09080b283531ec411885b10c0217843d840d781ae22443ff40678f4a012c0d48066835f191c5e141a5894e1bf43694159882e1ef20a0c40506f104ee1da87c282331bdc37c878082270ed4004410b8ed61a82073c68d0b4a1a1a06dc3550211035e31e8869065d019e3d282e900cd02ce08c8368814b27bc4fc86630f550236359883909c101ce27c85d8808f1edc35a81a4807f1e0c3d6402f914a1e2c19d83cd0f6e00fc35a87ab0f5a01cc02385f3173200bc51887a70f5221744d089050c7a1ffc50188a7077227fc508884b105627bc4fc88d70d2a156c0058733089e2ebc311861b0c4a2fd458f808d06e22f4c2dc87b115721a0c2b48ac116921d3c0a08adb08360b4439c86ac811b1e8c01f87b70d6a1eb40d2802f0c4a1eac03980470b9a02ec310876b0676189c3d387a90f5e04140c687c7011a1e94354841710de17ac1e885ef099a00e40f487f9014a1ec4213813d066a12bc08940a583d200e43d387af031a04142ea83ff0362157c05287a70f5e06340828339067a18ec0de8139048d029649287410e5a22c407384af02ce19741788158807f1e8c017833b0c4e1e9c3d487af020a02943ef822d007e0fa41ee87f5010a04ec38a84210c9a1f92052c7a900e61edc01780a50f4e1f1c3d286a90b8a1ebc0c686230676189c3d687ab020a02cc3db842681671ec41b080e7121200dc0b384af02e6211c123808305f61e143c3876b008e1ad419084dd0a3202ec1cd843b082e1dec2f7886f0422257a00bc0170861029619a87a70f521ebc08287a3031a116c3db87ad06e21f1c2188965125628c442e89a10676241431e87ff1406229c1dc89ff1422212c41587ab13de27e446b86950ab6002c399844f159a2b643a6891b067a0ce41b7836b005e189c5068565175e01cc311861b17ea253458f84850f622adc20c89231582106c56a87570f42103c5958701014a1ebc08588730116066c16182ba814b2d2447784cb03b626d40cd81390b121f240d7860301ae1c3c0598941111a036c05284508167119405982b483b701cc3db833b005e12143d887a70f521e8c3e387a506e21aa42e287ad066a1ebc082818d08b60cf419c86270fea091c0b381bd0e4613340ed804f07da0a2416c8417093a02ea228c451077512163d387a90f461f1c3d286a90b8a1ebc0c68335067a0ce431381050f5a039c44e803702ce05cc2578247037a1c8c266849d12de0fb2218c0150032216a217caef08350cee3dc8623005d0c1e58486da816710c4413402f816600ba144c7af0f4e02d443087a507161aa4367407380e60cec31183cd0f71075e20c8ab882db052446d40738f5a1d0c3db816d0e861a0c039416d8f6216ec3d588530d6a1dac3f7872f0b0e12140e780bb0a0a0a2421786fb0e2e1fe421d851880e71e8c2e287ad14061ea4393874314621e9c48286250c4216240d78bd30f5621744d0863d0ffe143c34a8ac3114e0ee44ff8a11109620ac2ad814115b6002c399844f0e9a106c03985690ed61edc35a85f316922ebc3118bf50f72186c58f88530f8e1d1c3d28b990d520b443568ab90e5e161c35087850f0e1a0449781cf03ae1be42f187bf0ac21342039ca310f4e21744d089050c7a1ffc2c4850f0d2a2b0c45383b913fe2844425882b0ab62f4c0058733089e1e8c5668ad50f6e1ad42e287ab0ed617cc5a48baf02822b6c3a6841b0c462fd430d8b1f10a61e9c3d78105031a01cc3d387c70f4a1aa401b87af031a17143d5876b0f6e1ad43118627020a0d8448487c901ce12bc18983210272059c38288470ef6020c38d87850f0e137428c863108761b644af86f90dee1d4a039cb9900e60b443928b090c661c6c0b68307029208e23a9c41507f221ba3a3c7df0f4e0d843d7810d01ce05ac21e83e88e871c9c017473b8f5e022c42340e78f4e039c3d747398b1206ba394c21110dd1c863ce87a68ddb23c424246058b0e178a1f4c03f07d117963d885b10bca1772301cacd08320be2158c6030c0904be59a82b1025d192e4fc88d68b7316e432541af940606bc3d6469780fe1a5a2b7c7af07ae237a192c09705e509ee13d83250add1b3e256879f082a12d222ccb3d08b11b0e39d86f70dad03fe49d83788103020407f46b98ab62b62358c197121d175e23785d688ff186423f46af8f2e22141bc43ef8e2e1e5c1ec429b8f5a0c143f584cd07de01a414d46a78dc6118a34bc0830d2d1a861bc87970d33128c367469791a61a1a331c663011110ae454837a884710ac21141a58f6e22cc0d2468f91ae1a52322c943092a250231bc3db0a91176656c85c395de0f9a2aec7af020a226a06dc94301b6) (q (ReplayFast.packedGroup 6 0x18ac32c44f78dfa13dc2a245b58b6a1e521edc3db065e26d431b43c1801616bc39984990781101e2df8406878f14dc1e343e795e20f9a207caf1081d106e578841a8ab72bbc20741c18ab607022dbc55b15b513e627c81c087730ee44fe45af877227fa005c3b90015169e44c86668b1322644fd4549920a18f21edc3db0c79089611287b087e31cfc1f84031820a00c2081c1030a91018e03187a883e307c42e7454f8092191a260c43d0a9d0bbe17787b2884b1d2c21242eb85d61eba10ec72f04390b0e0d082c283e707cc39244438886198224dc5890f610b2626087b8831f0b240c741eb83ba07aa113c0fb044d0f3e2d783ce846f08dc3d843f189561c5c2c3876b0db10a5e2db8629052d0f0641583f081af035c4da83c081af002c4f789fd0e66126c22d890501ad14de1ed872a89331eb450185650ef503ae1b080ea8497092c3b7433386661cb21f6c3ed0f6111d65668ad50cdd0b563d881d305a911ce24c87b0854311d423985ea83a31ecc15081d085ef1ec424185db03aa14da087c10f05ed13c626885a70be90d161a284e485df1dac32142b7856e0bbc27842ed8f660934176442b8f4e07341aa842a89df00e401b84ee8d5b25ac3dc41e783ce17aa330c43b0a7e198422e46958f5610ec4b8466f8dde1e8230fc8c70f6d09ee3f8827a832f0b4c0cb861e8873017c21c85d992321762325c6b50c9d166e3bc89268a1b1aa4286439387260e24137442d8c5e0da4100802b08590d761ae87b08b2321c432445898e5e15ec2c844f389e61eda260c39d103e13020b6c5c90eba0e7a031c7a700c605b22bac3050739044e1b9811287bf166c37943c383760f7a0c7c18f07860d94487455f849a0da41eb855e83831d343a785a315b102060ff8080814b24142ba8589014900663d981c10031152635485990b8217aa18cc9050a910c562d98592825b0c5418c812c8b071a7c2a04019803e006417687b281f3160c37d875481ef1ebc518864b0d2903c64de87fe81df03dc07780f101f102963d589ef014a1a543378165145d15763d980b70fc107de0fb81bc83fb1ec40fe82d483d7007c00c81ea85d705942ae429385260bac2a645258d5a14923c0c47f17a51dee5088a268b531cbc2d44753959a106446445258ea61492376c0830c362402350c3e90d4118ee28186ec806b1e9c0a680350c751dce3d880850c5e125c0e287ce89e71c5c0464345868a122c08c41eb897a07340f544798f7211e440c84f28edf077c08346d78b661b3a34ec4af024d108620a8420880f101c3f145a98b521d0434e87b08da31b4441a86d70e82049a3b6c74106aa24920f3c1e70be91a76406821c8b4b0de42d2869c8ec3160c1be475f81ea051a10ec7410b5208723aac6d7106e1b4a33fc67f0f71173e1a683710685018e0378063028d0af60e982bc8b7305243e443d18b9e0f42120c60104821ec21efc0f301f6170435185ea804b1ecc1d5802480bb1ecc02e85b880630dec34d8031100d084612c83df04220df226dc4db02551d4e2d187a089ab2b540b8c7a109aa2b8a0b7c17102dd11b623684b48c9b1ea438181468a9f1c541b4846f038e1932250c4af09420c9a19dc409067505be2b2854f0f5a000c0b7837a8e8f1ad441e44b9897225dc44a47438876117204cc099012e09b239cc4430cc21962396c58d0f9a15c44894725810e00b421641478f5205143ef81468b3f069c2cf89248ddb13ec4a981568d6f017c135408d811a1eda325c1650f5627bc32543bb83220eea358c7b70e9606e2144c7a709561cc418b81a705111a7646882968cdf1eb450185650cdd18563dc83d709d506c60fc81b08a17142c30a469786d60dbc3e1410984020422210c5ff09690bde1b482f7084103ae0a480eb026519f63d8868d0dd90c5e2558731062d064e39881928cc71ebc46c83dc8853184c11c42c38f4a067c0ce82c3085113563d085250c0e2b8204ec0f50f1d026e04d809d04d9094e18284d50a99020612980808c8f013444385ea82770ecc09d46338f4e03ac0a4812c88ef06d40d980d30c8a1e921e0c3c1138e0ee445389a1133e1ff44e4422583e20892202c5a5080910b60088476811310b404442bb85761e9a05fc3cb017d089e0798226879f1adc1e742978d6e0a5a11bc1f1046d036e0f880da8c630b3c358462381161a5a30ac9290f6513ce3dc84f3072d0d460cb8350874309741d04015803200540ab4613803e006c0ab4127824e1e9a301c3050cf913a627487b087b31b544b383d88bb317643d945ef83c60df20dfc1bf1239178e10383ea851b0a3434e45e183aa09b22ecc1c504d9089e3a582268bab1b1417a88a5111d16e615282708b531cc439787a7006e1ec22afc059118115463d383550e41023e3d783d7011e209228ec8f306d10b7e16f87aa852f15ec45640d1899a167414b40c38f4a034416e80c28a1f017c138408981121a52271cb3f0e1d13863d288af06d2011405c44db8e06135a25cc7ad0ac622521f5c2770a860df21a8c2cf06a102b6133826901590d1e1a3861307d50e8617f83a0893b1ebc0c685a8890b0da421e847791421d7a137c7b30fce09ba06bc72b0f5226d44de80d688b727e42a88a13109511463d1818d116d112e35185c50b3a17aa218c4c7127910161bc88810f7901e63d387a30f6200dc02080788253) (ReplayFast.packedGroup 6 0x1ecc2808b0b1062145c58f8b13050a13a41c9826685af23bc28f84a7084602cc3748bcb175e171a062c1990f4e1cc425588fb040e1eb43bc86b50e6212ac1fb829708121fe43ee897b00ee111c21b88aa8173004c3db86b50be61e2c518892d0a6e1e9405a899f07b616bc24c882b0f5a15941e08a030f4e2e645e98b0b0f661ebc0d080d303ae1d2c27e84310f1a1fd407b816902d627bc14c8501049a1d645d780b91236169a05cc7b30a022c2c49b8ac308ea2c4c28b844d0efa129c21180b30dd22f2c2e388ef08b22d2436e82bf0f82227c1f640138f121e2c3db80130f1a1ecc3c587a50f5e068403f8185049a0eac3fa816902d602e443f80a1014e072426c855f008a02f418f40b98f661e940d0807f0172031402282d680271ecc12687af0f4a0eac05a87a7023e045c08d855f00260bec0e482d70fc209f43a587070ba2192a2cbcba5084614e443585968bdb2c4c41885e1964e0f7e47788e70e1207d43be85a087ab07541ef425583e61ecc12a86d886c70d8c43a83d48bbb224407845d78166108a136c7b3059609b21e3c3db11220f1a2e0c7570b6b20c447485d68b43129c5e585970845162e25388ef0b16108a2cbc6e90165162e46a80b283af2b343a881d709f1115659e8454865f26f4197446588ca1dfa29cc4651779147e45e877e89ef2cac3ad400b80161cda253cbf50e3110d65fa853881672fd428f401180be10d2006c011001a02cc3a58915004d11c61d5873284cf10f413343af8c920eba068c80b01a10f7e1ef83788243168409043c5801a11c21dfc1010b6900c601887a681d7041407542bd857a1eca193c5bb064d0b3e12685dc81f703ec2e041038202040a127c3c5059d08161df824e80530814014424b894e13da0f6c1ed049507ce00681f28b1315242c444f18e96223a25dc1e704560df21e3c3c70ffd025e4a1894108ee025c08c83ae87f31fc43bb43e98f622adc1f4414391a2165c1bc4121828612ec07a819f112901f60258121040a01f21ddc7a708161f421d7c5e10da90d2e10984ec85031ec40e981fc80b70bfc180805a84df0a04137405b89fe157c1eb87b30ed6016a134c7b70b8a1d2c02382110969099e125855483f317b442785f0815f09a4133868d0b0e02ba0d8c1f9036216ac34b433586fe105c19a83688577081c15d40af8ed202ba167c34b075e0b3c1dd40c58f6613840e487e104f20a0406241958f4e052c0ca825086ef1b8c27841af835e199c1fc837680e72adc3d88acd083201ca2b5c6a90e7e16c4210858a8aa7246c2b644fb803a1a6434743e995821d4a1a9c92b1236100213dc7b107d21ecc2c3876b0d1a1cbc31c862504f5093e1a9863082ff05fc3d841838f72093412741158ed6045438b818289ef12c427b43fb87f61e92235c1f30981055e27d850302ad103e4cf831886eb2c7c1ba431b86360c3438243758e0205bc59542af963e1d6c3ab8b2b0a022c24364416f8ab615ac207409195721ec45668b33166a0abc048866d15c205ba159c0170f621e9c15982af12ca0dd434d86330bfe1f243a0855286bf1e9c082818d06bd0dee43a845c85332b3435c861c808711ac021837a81a3034414c44db8d7e24dc26d46419292094226dcac315aa19ba075c18d006e03aa00fc7b30f4e00dc26d401d803e0074320415b82b605d4066461d8b86075c36445bf8b7e1ec20abc90302ad181e088818706f1073617681cd02ad0fc643283f086bf1ecc12682cb006e0d8413a801706bd18162a5851886ef2f0c5e281af0e261c4443a4241936a246c3d183190a461afc471847706ed05c648d87a30f4205c45708ae30d7e090430383d30ad9175e4778bf50c390c9e397868d0c09082e1908326803708e400d8ae11242082c03dc43b0a7e160202dc619060201ec02d85d68e8b1be437b88748e7b1edc3a5894a8e671724366874504ee1d82386c8d10e191cae43a847c8b471e9c4cf84fb0b45149649b85248e4b1eb43ba872c8e1f013407a81428e1b10fc1bc45cf937a173a37dc17503661e42379c1d50ea91bbe222803e8217161c08545e18eaa17242f046d98aaa1b2e3d982cb00b209b2214cab908511b2656086728d3318ec360442983ca135427d86be83cb2ae43d88ad509aa1e8421486be83b307940ec84ec88f724b423d892a8ce716dc1f3464783d618ea05ec279050202f2312c76b0c4a02ec31c8698847f08fc4074643892e0d0a13ac7b303a60eac13a426d8f66074c1d5826c8b031eac3b580770a36190c28c441d8b4e24dc55c87b105f210a420e409196662cd415980910ce619b4323416f82de1602338c70f163e19c234ec59903cd112e3a5844a80a3238c0ab4043829a010c02845dd87660e941cd41f185ea07c22b1c6c90d9617720bdc19f0ac605ea2fcc7af00fe17e2333cbc30e222f12320c6411025106e217856b0835168e31b86be87cf170c1f3856b8b462b522aac1f306d104960cc85550ad500a609280288cc312ac3b3873d0d990fbe1f787b68a93152419789b50631193e35f89b50c6d191e0b783768c87066434e463d872e1b1432742bb857609dc315c37d0e2e1c32314c4bd04e1173e3ff889107b50ab635f88910b4d01be2a8806f11690aa634d82a9055a220a19dc33b0f61170607985c1129d0fee02583fa85630ac43fc45bf8b0e1a342ee45458d46))))) (q (q (q (ReplayFast.packedGroup 6 0x132c3be82bb02f218bc0e487e1050609f458f8707164e239c0fa8bcb019e093c37442bb8f662ebc3db85f30a021e2c51882310f5e27bc1dc849910562c2c039867f01e203dc1f48b130a2e280c3d685650016113c0eb84fd0eb223bc265877d0f62059c009874b0b8a06b418286a908421cb40cf849d133e0c6435f893707da1b7447381f51796033c374857317a62f1c08e8bb711f22e9405c8934849f2f4c127833d08250ae63d686a90e96171426e84210dae1344396844108da117214ec7b30756004c35487b70e9609343c587af01160a743d886d7056f17143428683079e10fc3ee81a710510a7615e8279009d083e2a4820f078d09de16d829c8013068c00442118f6602dc1628272840f06642e286a90f5e081c2a183eb04ee131c262871f082a079c3fa865f0606067c0d0888104210ac620b83d085570aac1d68402851b05ac0b4846a8513227c2d5427f8f5e20045a488e90efa129c21180b30dd22f2c2e388ef0a2e2c4c3d08ad50a9203dc560424991161fea080c45f0202234433d8011117107363d9824d0596017400a86130399090e36a87670ec62f145cc8acd05321d64474877d094e108c05986e91796171c47788310a2e2c7c58984490f0e23441f482cb075e017c119814315722b0456a87a115c22b8c0ad89210c1e0ac41bd4231914e14dc107c99f016a24aa104c5dd0a91076e3d681db056e17ba103c199031a178a0ffc4410e5507e60ff824883b714fc3024065812617340d3806483b31eb425880c102ce12e20c2c2ff085905c63d68083110223e4259889482df1ebc0c08399010e021438a415f8f5e0f2c46f409d8f5a1014032804d0ff214cc04e88a5084d05062b085670f89048e35d8432822f15cc067410784021f62028c6bf00a20ab2040c9370eae2b0c474867301010356230882881a7141c282897b034e105c20240cf886a175a061cacd093220ac0eb893109fa1d5c474877d094e108c05986e91796171c4778831053213ec2e140a78e961ad421883cd0fe9028656684170f7a2ae45608ad502e1023e107882109d9019e3558461082e0b0a032c8810281013e160889f0571004e1e6878b0f4a02d43d380130f6e023c03387ad01421ebc03f87b10d1a16ec0d08065030a06643fa8167009e1ec439a84ab0ed61ad43f786950c5501963c587a5016a023c03380a10f5e01fc0d087a70f6e004c3d885bb0d1a1eb41fd8065114200043d8876b0d6a0cec3f7897b07e102861e6878b0f5e023c0f987a500fe06841fd806500ce1eb43db8013016a1e9c05184c10aaa0004255876b0e621ad43a586cd03aa0e842188925030a0ef40cc80a081471ebc08b81690fe902863d3815f034e041a047c3cd00261e2c3d280b50f4e1ebc0d0807f0146061426987f503321eb40b3804f011e1ec434685bb0f621a5439f82d110d9023e3c587a5016a1e9c00987af00fe0684051818503321fd40b381690f6e023c23784ff014d023e09180d30f161ebc3d281a101461fd40b584ff0c321edc0b484970e96023c03f81850322004c05a87a703b602840e3878906d60dbc28e894d105a033c40b84cd009a0b7406182c703f209fc06a412381a61e943c587af0342028c3fa816909fe023c000816b0f6e1d2c0b3807f09a61eb40c2819103321f5400980b50f4e17143c481230f4a13fc30c8497069a02840e3894d06d60dbc28e83e10d2e20b4266824311fd048e3b586b50d2a0b7c14441078f4e12ac3b586b50e620aea06ac60105e5034e3c587af0f4a068405187f5016a1e9c009807f030a06640b387b7014d02f621f859e814f17143a5864b05be061c0d340a38f161ebc3d287b7016a1e9c08e811f0e96171432540958d722b041578ad511d21e843be83750b1502462ce86a30e7101f647384e30a020244183405b913e0252027c53d097d01162ad804502dd012e217841b008b106447040138f12004c3c587af0f4a01fc3d981a102460f24412816b023a061402282010f4a012c1b88191079204740d0807f0a52044c17480a300fa230c30c81df06860b3c11880d5105901163db80130f161ebc3d2807f0f66068409183c9104a05ac08e84d30f5a059c0c28199016a1e9c255824d008a1ec427f82cb092e016c1eb87310e96041c0e284cd0f4e12ac2e286b5008e013c05381d90be208241a540a78ff20fac03b85c90d6d011600987270f161ebc009811d0f4a068403f83c909a61eb43db874b008e1ad405a87a70e7e1ecc12684ab104a059c0c2819911f6081c01c840908e21fe432d807700be011400082ff0fba180c21b895e808b1ecc12687af0f4a01fc1e4882502d6068408e81850246023c2708045004e029c1a08271017a1c1205cc74b0f5a024c2d881990ef21a8c2ce80d303ce111c05c80c1086e0c52142c5eb051a1baa069c7310e96167414b85a5034e0f0c47d40b98a5e01dc29f8592814313fc17340138f121e2c3d280b50f4e1ebc03f80130f6e1ad43a584310f1a149a040c77d1062162a009c78b0f4a02d40098b9916161ecc4968537133e0f6c2d787af034201fc0698a310f5a280c24c83c10aca20ac3db80b90a0214a41fd80810f4a1e2c3d780b50f4e1cc408f84248103061405089ef123627e42d3868f126e070456184fd0b6e0f9c3ac878d0f5e068403287b30be62f4c3fa816901022d2447482d702d2) (ReplayFast.packedGroup 6 0x23bc41886c901ee26d4078419387aa1f820c5c7b3065a1c2c162885e82f3112414181010b4903fe58f8b1306ea1782001c7b70d6a1ecc3c587af004e19fc0d6830502d2059c1d580130e96016c07f81770c5e23140e4822f045a01b41f282ed01ea000c449861e81ff1e2c3d787b3004e19fc14681ad076a0c140b380cf8f161ebc3db86b50e96016c3d689630f621e142dd87350756024c12680130f0e033c3d680130f161ebc220853f11261eec07a80130f5a16342b0853f0f620eac3c587af049a23e415e8147033206443b1815300ee134402f88b90ac5033e256895f093e102c2bd82f70bb622040328675018b1114008405b823a10c2013c3cd0f6e1d2c3d687b3049a1e2c11880130f5e1aa42e281790d6a12ac01387b10842016c041808b00fe021c5a480c517321ecc2808b0b0f5e27bc1dc849914061eb42b2800b146220ac22781d709fa01cc3ac88e90e621ad43d880f9095609340b383d7000203fc00085c50d521ec421086b50be61d2c3d680930f6609342808b0b060a0e144af8baf00321df431d89b501e203dc1f48b130a2e23bc2e38bcb019e15cc5e38bb71746239c5938b1f044e1c3207fc39b0b921b5437d86f70df203fa062c39f072e0b5c40a8305033e034c396405b8f5a1edc0bc87310d6a009c3d880f90b8a004c35484210ff212ac3c587af00b61eb43db81790e621ad401387b101f2171400986a908421fe425587b3049a1e2c3d781670316059c3d687b702f21cc435a80270f6203e42e280130d5210843d9850116161e2c11889ef077212645018565001628c4415844f03ae13f403987590be62e643a5830512c61cb45d7895f0c8a246c10780f707d22c4c28b844d0efa1e2c0cf849d0f6e17cc5cc87ad00261ebc15b8b4911de171c5e580cf0dd215cc5e98bc7023a1c9c5db88f9018a19c45d1418b8736172440a87e30cb60af408e829c80b70e7c0c0816d102a034c32d402782f21cc425587b70d6a004c35487b30f161ebc3a587ad049a08c4013808300fe016c3d7808b1692021c03f80830e6212ac35a8b990f661eb4126816707ae00040c587b3038a0b2c2e286a9161627bc1dc849914061eb42b2800b146220ac22781d709fa1d2c049824d0a020c141c281cd027e09f40fb87850f0e1374115418b8736172436a86f70dfa1be407f405b872e05b418286d512c60b5c0cf878704d2098c20a855912be152c28a40278f660b2c0bc873109561edc35a8b990f161ebc16787ad049a062c0bc873109561edc35a87b3049a1e2c3d78167040e05e40c987ad0f6e1d2c35a830512c60e143c587af02d605a40b387b305961cc425585c500261aa4049824d113e013c02d82790fc204fc0ea83d711421984369832b005a1bdc013804d0a9e245408186e51102224c13486550281064e5a48385039a0c143c587af02d605a40b3873109561edc35a8b990b8a004c3548b0b046227bc1dc849914061eb42b2800b146220ac22781d709fa1d2c04987b30a021e143c384dd0456047424b872703260e14182878b0f5e05ac0b481670f660b2c3d6824d0026163444988f9033201dc277805f0bb20ebc1eb88c30dca153a0c9c95f082a1a7403284b5088a084c29a819311f1081e1cd85c90daa09343c587af0736172425585c500261aa43db874b0f5a024c3c2878709ba146432d8257005a1ab40008881053a047447c85f90b1a0ffa0c5c39f072e06040b683a9060a0ed40c582e50e8e1b5402f81d504e608441418153163e05843db86f90dee1eb43c587af03020b940c681990e96011c39884ab00261aa411889ef0772081c28382c3023a2094393836b02f6215411e84410e1e12e2161c7870f0a1e2c3d78181031a267c3db874b0f5a011c5d787310d6a17cc2e280130d5212641188a030aca002c518882b089e1ecc2808b0b17a6109421880a7034e26d40bd81a10b3215ec34e80f1125613cc55c863703fe0b0c06142d78f5e029c08e87f484c71be437b81ff07fd03fe2e286a90e96024c3c2878709ba146432e84b705ae10dc13180fe85af195432f42c38d0a2d2215ec7ad0a7e163415dc65b11f10a7639886b50e961eb42128431034e23e4377424f82ce1ecc16587ad049a004c3c587af0a7e163444988f9033201dc02f85d9075e0f5c372854f001d08ae5d781670e621ad42f985c50d521d2c3d68bd3084a13244da80f101ee0a643ac88e90efa129c21180b30dd22f2c2e388ef10622c7c4688449089608ec2ce894b0b3614d420a84f306521be4332814082f31edc35a87b3049a0eac0e885c50f6e1d2c009878b0f5e06b4182822b0c760ed433f816b02d2059c5d786a9161608c44f783b90932280c3d68565001628c4415844f03ae13f428085f312c60a745a481790f5a1e2c3d787b3035a19fc0b4816b0f6e1d2c1828963053a2d24009824d075607442e2822b07a60b2c13a828304fa2c7c585878b046227bc1dc849914061eb42b2800b146220ac22781d709fa1ecc2808757049a0b2c13a82a704da017c0e987b70be61ebc0b5816902ce2ebc2e280130d521d2c56687850f0e137403b851b0aae1d8c48d87d3041e03dc14c883111de132c3be82b915722b0456a87a116262c9c47381f51796033c3748bd3069a125c140851c82f31ec403984210dae1d643968893033e03d44da80f101ee0fa4589851711de)) (q (ReplayFast.packedGroup 6 0x2e431785d9027e2ebc115805f054e1dc403b82430aae1bdc1bb40b98f661404585878b04621ebc4f783b909321eb42b28a03001628c4415844f03ae13f40018389039a1b140108731136a03c407b82990eb22e6400987b7049a171435484210596059c0138b4911d22f4c07c87f90e96016c2f980b9163e20c4477851f094e108c05986e917962ebc2e34073956e12043a884fd0e62000c36280f900261aa421087f90e96016c2f98b990f6614040b4816b13de0ee424c882b00e61d64079834105fe18645d7862f017221f458f8831089a1df409087ad0f66093415f82b70ad504865a488ef0b8e2f2c08b8bc7176e2e8c4738b2716260fa407b89b5041103ce001838902ce171400986a90f6e10841e686c50e622e6404987b3049a2f4c21284c901e60afc398842509921a0c01383cf12f503ce5a480f3163e11240a188d10b3a166c080c2a7020103ce2f987b30a0220c422688ef0a3e129c21180b30dd22f2c5d785c681bf1fd40cf81a101960bfc18083390c5e049406f80d30b322054081857b0bea13cc046839d009a0cac2fd85fd088221d427283050822048206fc7ad08e215d439640cb8f0a1eb43c3873109561d2c04984250992031406986ef0b3d031635485990af60efc04f86d28173059c3d68449017223e401f40278e62109426484ab0e961a0c34282b7079e1c5c2cf80c5075d00863db874b0f5a000c3d9824d0f16004c3d783ab05fa0bec31780df0f621b2c16581d30e2a228413a837f005a1f5414f82a30d5217141e680210f6e004c3d6874b0f161ebc3d9824d00060bf417d80df0f621aa42e2878705ea1b143c284dd04da017c3178167004d00863fa816f103a068c0c883050aba054c1ab82d50436008412280cb096a04843878415088a11041f740df8f161ebc00182fb05fa18bc3d9824d05ea1edc3a587ad01261b1400987350b6613c426384c9079a1e1c35487850842037c3db80130f5a1d2c39a80030d8a0bd42d987850f0e1aa426e83cd136a13c4264878b0f5e0bec17e862f0f6608c42b28a030016024c2808b0b14620e3c4f783b9093220ac22781d709fa03cc3c587af0f5a000c17d81670f6e004c3a586c505ea16cc3c287870d52137417e862f0f660934136805f004d03ce039875902ce1ecc12683ab03a22f4c5d7874b0f5a140458585f3063e011c01387e10c76017c15380f104d600ec07b82bf163e0fa45a485ec81bf1fd40bd881d03420c14396850712f6166435986af013f1a04131403b8d5223ac22488d10b3a1962013c51b0e961eb403b86c7033202342cc829c80071e243c587af0f66000c0b283cd08f1000e3c483cd00050056141819280071ecc3c587af004e0b3c1188a030f5a1594005824d0a022c2c3db8013146227bc1dc84991056113c0018b990be61ad42558731002a0e7c1cb816d175e0ea418283b50e8e0c5c36a81d50dfa1bfc322803b0e961eda01dc05b0fea06840cd892b00761ec455c81ef03d613e45a4863b09fa02745e989b50b9e27e434786c915821d64474877d094e108c05986e91796171c4778517162614942a986be813b1ec411a87b3059608dc112880f042202dc16d809f05e500ee0d0819f0d6a016c39884ab0daa1be437b83170f5a1e1c0498785102a220401d81a1033e1eb4222850703b6160c3dd403b86f2069c2028925080e01341b8844103fe048434f836309c90056001873109561edc35a87b30f161ebc00987ad004e1e1c049824d02ce05a40b5803b16161e2c11887b30f5e27bc1dc849914061eb42b2800b146220ac227816b004e05a41338ab709f213f43db80030e621ad43d880f903f22d240b385f3173209342808013070a2ebc00a807f02ee18bc4958001003202741e9863b163e1d5c474877d1236083c07b86c9158220c447785c71796045c5e38bb71746239c5938b1309d224dc35f89b50ad900563c587af0f66009c00187b70d6a27bc0b5816904ce03cc02d8baf070a0ed41828b0b04620ee424c8a030f5a15940058a311056113c55b84f909fa1cc43d880f90b7607e45a48167095617cc5cc82cf0126093428080130faa005410083710686037c2dd829702f22204264815881bf2c7c3ab88e90efa055c3c587d50f5a1ecc12680130f5e110429f858d11261eec47c80f5033206440a3807702a6037c02f82c504e1055e4da8baf0f5e05a43d9816b03f22d2455b85f31732140458581610f6609340e28ab714620a7c152861702ae267c07880f7158213a449b88090d7d07163f081d50da6127c38b416196262c9c4738ba3176e2f1c08b8bcb0b8e23bc41886c901ee03c4281895e802b2ebc1c283b50b762d240b387b70be6024c3d9824d0a021e2c11880130c9613240bc8b1f0eae23a43be81c513920054309850302c2133c25e87f9058a143c03b403b84ce07e41cd87b10b92205401d85bb0f0a195c44081d50dee1be4109805b045a021c23f864b034e111411787170816081c01f851b0ac2050410a86930d3e1a1a117c53f086e146a116c7b10f0a16ec39887ad0f0e0af438b840b00ca081c22287ad057600fa103c2070f61084e3d887850b761cc43d687490dbe1b844498717081601942228533040f14ec1a386930bb503ce3a587b6813b0c142dd87ad012611240bc80f3099202720e2c7b30a022c2c5e984a7084602cc3748bcb0b8e) (q (ReplayFast.packedGroup 6 0x2c7c2b680510101008655b86c90eb223a43be84a7084602cc3748bcb0b8e23bc4188b1f0ef216742a240118f6e00ec39887b30f161ebc006842509921d2c00186c5046227bc1dc84990f5a1594501800b146220ac227838f02ce0f3402d84ab1732004c3548093049a03e4013878b0f5e1ecc3db874b00061b1402d87d5136a1cc421284c90f0a2f4c1e6816902d607e45a4838902ce17cc00986a90f0e024c1268501161608c40cf882f11f2044c0cc81910042004c41783890f161ebc0b5816902ce1ecc362824d0f6e0b2c2aa800100ea176409f859f1102157402f82a700220eb403b86750a82115c1a384930bbd008655b802109f20cbc27e80f70d921d644748baf0efa129c21180b30dd22f2c2e388ef10622c7c3bc81430b3a04042a2402780e602d42fc8199004e10542ff83bb120e166414a809e817f2f4c3d781690f6605ac0fc8b4902ce09342808b0b04621ec455c8555039a13e400085d901e22ebc27e859f1102017c07b88cf017102f62c680390f621aa43d6878b11020de422284df103612b40f182f7015217e2036c7b3049a067c47c806d015202ac31440b98d922c7c15785b4813f220424440738e6203e421284c90e961e1425586a90f5a1e1c04980cb018a1fe42cf8881088a078a01dc7b30f161ebc00687ad0006093400982fd05f618bc12a83cd0f621cd42ea84c700e62c2c3c582310f5a1594501800b14621ebc006800305fa0bec12a8ab7090227bc1dc8499105613e427e87b30b8a1edc3a586c505ea0f340b581f91692059c3d889b50e6a1754264862f049a0eac0e88bd3175e024c28080130be60c4402387e10c760a9c078803b01ee2c7c15786c9158220c447784cb0efa129c21180b30dd22f2c0fa88e7164e2c4c29286bf0042009c205849f0bfe15ec2ed82f70b3e19d402f823280e71fd440e817b0342068c182878b0f5e000c17e82fb04aa1ec43d987b70e961b143c2862f00261aa43d68787019e034c2cc83cf013e0232013c58d0f5a1fe401f84f3088a16642cf4021833e1274207400d8f6e1eb404985651406000c36287b3049a1404585878b0462004c51887af159a1d2c0108b990be612ac398805b079a009c3d88ab90596035c00687f5033e068449580bd06820bfc1808baf008e1f94317899f13de04941ed83b908b627e4415868f03ae0a6456084fd0eb200f40398507012e166408189b509e6013431b81b308ee003c21483691626015428b844d0efa02e448d841c817b1e2c3d787b70e96000c362805b0b8a0f3400687f5033e004c35487ad0f0e1cc421287850992137405e878b146208c43d787b70e96008400186c500b60f3400687f5034224ac4da85cf0b5e1264415878517a6067c01380130d521eb43c38599017e1aa4341868507c6098c0ae40bf969202fc0418263011902fe5858ab901ae075c27e89b50f161ebc3fa81a112561ecc2f98b99159a280c2808a3107ba27bc4cf89f90c6e1a3c14c8ac10eb210a45898517089a23bc28f84a7084602cc3748bcb175e171a05ec59f12f61bba05cc7b30a022c2c36e84590b8e2f2c08b8bc7176e2e8c473845516921b6c05f828f163d025e3548881066a0de2039c7ad0b1a1fe438b807700be0eba01ec5c50d521d2c0ba869d082a2204134400d804e1ec43c587af0f6e00842e280130f5a1e1c39884ab0e96000c36287b302d205ac01e834105fe0cdc30c862f03fa00b400781d5001a087c2a786610da60cac305860f0c2205042a3403d804e1ec40018389039a059c55c85c500261aa43db87ad0f0e00843a587b3049a14043c582310f5e1e1426e803d0f5a1d2c35485c50f0e1cc4362878509ba26d40788bd31616035c51887af13de0ee424c882b03ae13f43d982cb079a12ac2f98b990126022c03f8097169224ac5d7804704561de448d8b1f00e500f601e869d082a019414e84b5088a196c304860d017200fa01ec7b700261eb43a586a90b8a1e1c01080030d8a1e1426e83890f161ebc0b387b3004e1ec4165805b049a00f43988425099217143a587ad0f66093434180bd00be01dc1198199099e069c47c84a90aee23da05ec6850d0612ac1d7826b0e2e15fc05e403d9692037c2cc810301e61edc00987ad0e961aa42e287870042000c3c284dd0f1608c401387b1071207344da80f117a62c2c55c80d7146227bc1dc84991056075c27e83cd0be62e6404987b30a02067c23d849d133e2ebc023822b0c6e00f406140f38b1a13ca06fc731084a1324255874b0b3e0a740cc807700be10dc38b83ae81731d8c0a040738ada030a01ec779163d009e3c587af0f6e00842e283cd0e96000c362805b00261aa43d687870e6212ac3d9824d01f210843c287f901be2c2c20c8acd0f1608c43d685651406002c51887af0f6e00842e283cd00e61eb43db80210e62000c36280f90b8a004c35484210ff21e143c587af0e96016c3c384ab0f66093406f87b305961e2c3d787b70e96008400186c500b6171439884ab049a004c0b58389004e0d0430c800f010e00b4006854f007a174c2b586d30dc6093a013cb0b0f1608c43d789ef077212643d685651406002c518882b089e075c27e8003071207343d9824d059601740b481670f6e008439886c501f2171400986a908421fe43c2878709562e643a580930a022f4c21289b5099203c407b80271692) (ReplayFast.packedGroup 6 0x17dc292859d01fd002e3db801300161aa421080930f6e004c3c587af00161aa421080030f4e063417587ad020a0c1404883910a121fd40cf874b0e59024e3c4878b0f5e022c5a48b0b146208c400189a10f4e02d449583db0b5e0634175849910560f040eb84fd0f5a15945018baf0f6e1ecc126850110ba06b41cb8091173227bc05287790be60a6458f8759106223a447789b50efa171c31b8bcb0d7e045c49b8bc7158611d435e40918f161ebc045808316922c2c5188231000626843d380b512560f6c2d7818d05d6126441583c103ae13f45d787b70f66140442e801313de27e434782990eb202045cc85f311d21df4047c5f307b627e434787ad0aca280c5d7874b0d6a1ac44af87f908820ff44da86370d7e24dc56184751626145c47785c71796045c5e38bb71746239c5938b1f044e0a5c3864081810e1ecc12687a7031a041400b83ab0cfe0f5c0e4809b0b720bb2005c78b00061e9c3d7818d05d61eb43db81050026060447c86a902ce163421080810f16000c3d387af031a0bac0c087b700261eb408288f90d521084005408181021d2c39240818f161ebc3d987b7049a06b438285c90fc501fe3d6856514061b7417c864f126d01f60a0826280e7005c09682ec80db18bc0be40658f5e041413381ed03e602140be405b8f4e1ecc12687af020a063400f835b006e063c3ea849d0346157405b81d509ae094202cc7b3049a1e9c0c68105031e007c10c835b0ab901560b881e28053108401386ce804317041418b1e802318dc26d400b82ce0c143a5872c800717141e6878b0f5e000c0ce81650fea046c051846f023e24341db87b70f121d2c31e400380061e2400540038f6e1eb400180130f161ebc35a84ab0ed61cc409186490dee1be40888065056a163c21d88fd002204741e485f908821f740d3809311021aa40108417038621bc3c2848d028100463d684410222069c04985cd0f0e1be437b864b0f0a1b7c37088750a621d0c334814080171e2c3d687b70006004c3d7800b002204741e481f100521ec2028c6a5108101263d684490ef2076201dcb1f0b8100463d680130f6e000c0888010805b158437a400d8ef20242005c7b70006061c3c587af00920bd400987b700061eb401487b1069a0f2408e80930e96044401d802d0fea066c1cf83a7074601445a48acd146208c44f783b9093220ac55c8931001a2c240d188bb0b86068449585c9033e1aa42e287870aca280c005844f03ae13f44408065034e1f74010837f044e105c07d803903862c7c12c859509ee01ac1be82d9136a173c4fc868f158202845898375164e23bc39187850e3a132c02a87e9010a18bc5d7877d00b203a40878135026501662d1893700fa0be40fa86db1796045c5e38bb7174a16f412582aa80ab12943c587af079204740be8181024a13d406c852d052501461e4808b04b60b040d8402d82d205ac24b802c80771aa417a874b000209740e3803b03ed01263d680130f6e000c088801080771f7426680fa805b05ac0b483d711420dfc0168379118601340814029822221642e281a701aa1f72013c3330f5900363db874b0f5a000c009878b0f5e093401383c909d60bd40c1816902d60c14354811100521e1400640298f62074c1a684970502147430a84cd000203ec329402780261edc00187ad02220042010c0930fba220415840118b8a1d2c0c381a70c9500362e286a908421eb43c3874b035a19fc18281670e5a158441780c10d9e10ec43287650c7e0ae2001c78b00061ebc0b2890d033a1edc3d78165014d000e3c4800280130dcc00440038f661e2c3d7800d0f5a000c362824d0f6e1d2c01d805b079a00443fa81a30336009c17f83010c5e06040c880290f161ebc3db87b3079a000c17f83010c5e06043a586c500b604943f2804706e20d043fa81a1033e1cc425580130d521e1c049824d0f0a012431787b30aaa0e0402a8059012e2054010404980921aa43c38039015202ac1d7826311020f3c33b849a809323b430c838100aa025c0348599102a15ec1e7808f011a0b2419581a506fa1bdc131828b052221d433b840d009a06a2014c7b10aaa015402c80210b920e943a381d50139009e3c587af001a1edc3a580030d8a00ec02d83cd00221fd40d0819f0e62004c35487ad0f0e10943c284c9004e020c1318755011a05742f4859f088a2372013cb0b00261edc00186c50f661e2c3d7800d00761d2c02d83cd00221fd40cf81a100e61ec455c80d7146208c449589b50b9e16bc24c882b09f213f40f78b4917a617cc5cc87ad0aca280c28083dd13de267c4fc86370d1e1b24560875911d22ebc023877d094e108c05986e91796171c47788310a2e2c7c589873d0a4a1bfc32386be804309bc16440118f161ebc3db87b3001a17141e6874b00061b1402d87310f5a024c126801302ce05a40b5838900220d041b882ff0c3218bc2aa837f009200a447687b100da163405e85990af6127c27940118f1608c43d789ef077212643d685651406002c518882b089e1edc3d9800d00760f340b4816b03f22d24001838902ce1cc42f98b990e96024c362824d0a022c2c0098bd3084a13244da80bf01f2004403f862f125601cc00080750032173c4178baf0b3e1f841e980f7054e070427e80210f161ebc03f892b01061eb42b28a03161628c421c88cf1236)))) (q (q (ReplayFast.packedGroup 6 0x9404280870e2a1cbc07c85f317322ebc30c8bd301162d240418a310462000c4d087a7016a24ac1ed85af031a0bac24c882b07821eb400a87b3049a1404585810500261d2c3c280190e961aa43d687870f6609343d7818d0e7a148437b86f904c603d403e819f0c9a17ec345824703961f8200ccb1f00321fd40c4839d034601641828ab712c6246c27c86450b1200e2021c6730b8100e627e868f0d92170200cc085010e1c545cc8baf0c322f4c0458b490f6609342808b0b0f4e063408280a502ee0f5c0e0811300ea006427e809901361f842e082a50e061b240988ab70086016403881b6804b1e2c00187a70f5e063400a800b0d8a1edc08287d5093a06040d1816b0712016401287b3049a1e9c1a880390e2a1574015830b061e049a012cb990e5e03e43c587af00061e9c005818d030201545e987b70be602945188231134202d449583db0b5e0bac24c882b161612740d181050faa0e2402c8ab70d920f040e084fd0f6605a40b581f91692004c3d688f902ce163428086a9004a2c7c5d785c080ab05ac0b48184804b1eb402482970ef2112402a837c802b002c36287b70f161ebc00187a7031a041405a80130d521d2c21083cd05d600943d68087010a020c3c387150f0a00542e483890fc61fd4220819f11ba098c2c6841700d6023200ac7b70e961e2c00187a70f5e063400583cd05d61eb40128085010e1c5402385f317322ebc30c8bd316162b3420c8a310462268405a892b07b60f043a884fd01162d242d784991056020c00986a908421ecc126850110ba02043c580030f4e1ebc0c687b700160f3417587ad0ff217cc5d78b0b083228c411889a1016a24ac1ed83c10ea213f42d7849910561b143d9824d020a21740098305071e0ed44b1895f0fea06243228441033e016446e87bb07fa26d455b891b082e141c00a8089012902061ce89ef014a0a643ac85c111d22c7c3be8779011d01ae2cc897a804b2c2c56684190f1628c4118800313421e9c05a892b07b61ebc24e819d07821d4427e85af093220ac00987b70f5a068c0cf81050faa1aa4210874b00161b143d98501031a21740c08167014a0e244f7858d0e5a0a6402c881100d61de43ac8ab707d20e3458f8ac1162620c403f845909960204585878b146208c400189a10f4e02d449583db07821d4427e87b30a021d6412687af031a041442e801705ea00945e98baf057e2d24049408197321cbc38b84a90a3e1d540ea82ed02c60cdc5e984a7084602cc3748bcb175e171a039c769024d002e1e6800a8073005c3d9824d0f4e0db41ac814f0c6601cc3e4802505da0e0c01c82cd03aa0914239400b8f121e2c3d7809101161ecc0058087146208c400189a10f4e02d449583db0b5e0634175849910560f045d787b7049a2c2c42e8013010227bc4fc868f038213f404b87050d5a07b455b86c90be62e645a485010eb223a43be892b07b627bc4fc868f156e2b042e48a030f5a1cbc35a80f90df6191455b85f3173227bc5a485650a0226d431b86bf0a4a2c4c28b88ef0b8e2f2c08b8bc7176e2e8c47386dd1236148a04bc7b70f161ebc00180910d6a004c00587a7031a0bac3d68787060a020c08280b50d521d2c04b81670fea067c04f895f082a078c437852b0922124c04e854c812f004c3db878b0f5e000c04880810d6a1cbc07c87a7031a0bac3d683050e96258c32287b300161aa43c38b0b146208c44d080b512560f6c2d7849910560f044f789f90d1e070427e85f31732022c5a48083010a021c2b28a03175e1404082885d01421e2c00187a70f5e063417587ad060a1edc04880810d6a1d2c4b180130f66002c354872f161628c411889a1016a24ac1ed85af093220ac1e089ef13f21a3c0e084fd0be62e640458b49010602140438baf049a1404082816902ee0f5c1c2826700322adc364809712be12b420a85f710de16740f48b1f090617040ea878081431fd40b6819f0ae20d4c22981e30d7e1054224893710de2c7c561849103d219cc2e08bd301b6120c2ed81d50d260f6423f409f8e961aa435a87870882096423e85e909161234359809d8f0a139204bc38b11261a6c3af40918f122c2c3c58a310462000c4d087a7016a24ac1ed85af0f5e0634175849910560f040c080a5038213f43d9816b001605a41338ab70d921edc00981670f5a041447c858d093a068c3ea8baf049a025c5cc85f30e5e1ad404e87b70f161ebc00187a7001606340c080970d6a1cbc07c801305d61eb408288f902ce0c1422987cd0be61ecc1678b0b146208c44d080b512560f6c2d7849910560f0405281c109fa14040b5816904ce2adc3648759158216dc0fc8b4913de12740d187d5049a1d2c2b88091082a2f4c2fb8205085a04241d0859d0692185c0ea80b705b61d54372829a813b1c142e487e30df6093438282cf03f22d24280874b095a10542fb84cd0b3a2c7c2e08bd3085a04241d0861704ca09da04bc78b0f5e1ecc1678b0b146208c400189a10f4e02d449583db0b5e0634175849910560f040c080a5038213f4280816b001605a41338ab70d921d6456085b703f22d243db801302ce1eb408288f90b1a27bc24e81a30faa09340d6810703160c145e9809081272b543d08b130a2e01fc1ef40918d6a1f3455b858d0f5a15945018baf0e9615c4358895f0c8a246c20a8401055a) (ReplayFast.packedGroup 6 0x1e143c3819f02ce1edc3a5842104061cb42c684dd110220e42738811007e12843e482a102a21b8c261401180261e2c00187a70f5e1aa401084190f1628c4118800313421e9c05a892b07b616bc3d7818d05d6126441583c103ae2b343d685651406001c42e80130a0227bc34686a913f21a3c35c842f001617241d58b990b0e1cbc012808b0dda020c3118b49163e18943c28787082e21bc0d7801108421ad425a84e701da17ec33c4011959a28c45d885c1136a004402240258f5e1e9c0c680ae8043001c346818d05d61eb405a80150b92007c04186230c421edc21080210f16000c3d387af020a0634105402189ce161c397843b0d420bbc20b828710dd007e2e480130f16000c3d387af020a1aa401b818d05d61eb400387d5093a0f7447c81a302ce1edc3a584210b1a1b3c273853d129a24243e484af029e146445f883e802b004c3c580030f4e1ebc08286a9000e1a340c682eb0f5a02d41cf870502ce0c143db874b0f0e1084014872d088210ec29f819f0ac223e41fe873b0b5a020c05d841710de12d4143848d0ba617f419f86508017004c35480070d1a09343c580030f4e1ebc0c682eb0f5a04141cf870502ce0c143db874b0f0e1084014872d004e110421d853f1126067c2b083fd0e7616b431a862d01761e1407d82b90dca0ec2003c5c50f120f3400a800b0f161ebc00f8087010a1864003401f80261edc3c587b3049a1ebc00187a7020a002c3d8818d05d61eb43c386c506be0b2c01b818f016a1f5424e83dd11f2068c0b3816902d60e241c7858d003e1d041ad805b016e15743b3813f03aa08340be84850eaa230c08c804d110e1d2c206844b0041001e3c587af175e022c5a487b300061e9c08287b101062c2c55c80d7146208c44d080b512560f6c2d7818d05d6126441584f909fa1eb436287b706be17cc5cc82cb006e063c280885d00262f4c0038389074a1fd40c489ef033e068c4fc88bb004a1a3c14f86c915821d642e08093163e2b342ce805108d21d2c11a82db09e6123c17940078f161ebc043808b16921ecc12680030f4e04143d88083031a0b2c0c7801f00ba0d6c0038031010a021c3d887a7006e06340bb83d700c201d40198063128d00c63fa8189073a04ec16d81a30f660b2c05b855d04e2085c19240078f621ecc126878b0f5e000c3d3818d17a62ebc5858ab901ae28c411889a1016a24ac1ed85af05d6126441584f909fa1edc1af85f3173214045668785000e0ed41ce89ef014a00e405c400780261e2c3d9824d0f5e000c3d381050f621aa40c6801f06b61d045858ab901ae28c411889a1016a24ac1ed85af05d6126441584f909fa1edc3d687870d8a0d7c5cc818f10ba00c45d787ad0be61ecc12685011616268405283d713de1b2456080750eb21704049855d163e08a400384e50e7900c63fa8189033e157413186f2804301a40684015801600541e687b70f161ebc00187b10d6a1ecc16785f31572035c16587a7006e063c1268105161608c44d080b512560f6c2d7818d002628c417587ad093227bc41589f909f21a3c27e86c90042010c5e9877306aa01bc2a888b5006a036c1c380a303f60544029819f0346009425483050d6200f41be838b085608fc01840438f161ebc00187b10f6e0d7c2f98b0b1572035c518823113421e9c05a892b07b616bc0c682eb093220ac27c84fd0f6627bc4fc868f0d92008428087ad01162d240828083059e2e641658037031e010c0f68247033e068c0cd8235004a2ebc14f82db0b820bcc58f80dd08d1010e3c587af01162d243c587af00061e9c0c68ab914620bac4d080b512560f6c3d989ef13f21a3c3d8835f17322c2c06b82310b5e126441584f909fa140436487b70be6010c3c587af00061e9c082818d159a1ec41af8b9916162ae406b8a310462268405a892b07b616bc1758499105613e427e87b30a0227bc4fc868f0d921d644748ac114061edc2f98013009226d431b81e51626145c477851f094e108c05986e917962ebc2e34043963e2ebc2e04039959a1e2c3d780030f620d7c5cc8b0b1572035c518823113421e9c05a892b07b616bc0c682eb093220ac27c84fd0f6614044fc868f0d921d644748ac114061edc2f98105002601244da863703ca2c4c28b88ef0a3e129c21180b30dd22f2c5d785c68043022c5a4808706be2e643d982cb049a14043d3818d020a0e7c382801f07ae2ebc1aa813f17a6008200ac00b079a2c2c3d88ab901ae1e2c5188231000626843d380b512560f6c2d787af093a067424c882b09f213f43d982cf031e04143ea81a311761edc1af85f317320b2c01b824d0a02063442e818113de05a40b580a500ca0a645608acd0eb22b543d08b130a2e01fc22684590a3e005401282891692239c5d185391796045c5e38baf176d00563d3818d020a007c5d78355002900963d389110f860d6c09540198b1a1eb435a844b04761de420a871708a60c2436840158b8e2f4c2d0400b8f120f3400586c50f6e1ecc2808b0b0f1608c400189a10f4e02d449583db0b5e1ebc0c6810510ba004c51882eb0f5a280c1e084990aca20ac012808b010e02140418b490c321c545cc872f01f200542e483890df61fd44f7819f13f21a3c0e084fd0c8a17cc5d78bd30f0e1aa41a987850d7e098c49b873d15862c7c02140158f6e002c362878b0f5e)) (q (ReplayFast.packedGroup 6 0x16340b58169093a068c3ea87b10d52001c05a82c1009e227c144807906ce0d941ad81150f86079c17180e1099a0922007c0130f161ebc00187a7031a002c08280010f6200dc003876b05d61eb447c83dd02ce1edc00c858d0d6a17cc5188231134202d449583db078216bc24c882b157213e45668931014a012c5cc800f06ce0d5408a8bd302b62ebc04a400f80261e2c3d780030f4e0634005810500021ec401b80070ed60bac3d688f907ba059c3db80190b1a17cc5188231134202d449583db078216bc24c882b157213e45668931014a012c0b58169093a2e643908151027212a432180cd17a62ebc04a400b80021ec43c587af00061e9c0c6810d00160a340f98181010a1302005c0010f161ebc00187b1021a002c043846f0c5e071c00987a7031a0bac3db87ad0f0e1d2c354878509ba253400187a70f161ebc0c681050f6200dc3e4814f06c207ec003820b073e1c140cb8167076a04ec2c088bf00be1144064821a80172b343c580130006000451887a70f5e063417589a1016a24ac1ed89ef13f21a3c11885af093220ac55c8ac10b6e0f0427c841b0f6e04143d880370f92054400b80eb12ca0d8408687ad0aca280c003885d093a0f7447c817302ce05ac4da858d0c6e1afc26a80450eb2190c5e9800b04b609345a48b091236090458986dd0a2e116447384cb0be612a42328005019a129c1f9859680171e2c3d780030f4e063400087b1006e04143e4814f06c207ec24e81a3129a22fc484820b06461c140cb821b02760324058400992361b9a000c789000e004c00780010c4e096c126868d00121e2c3d78001000e1a343138623001e1e2c00187a70f5e06341758001049a041412e8247033e001c31387ad00260f740be816700561f240a887b70b1a1a343b584a90a15002613d84610a190006007878b00061e9c3d7818d05d61eb40038105016a004c00580110ed6161c3978015010e044434680830cfa1da43db878702fe1ad4366838b01da0944257869b024e0774004800b0022001c3c587af001e005434687b702fe000c3d3876b031a04142c3872f0ed21ad436684af024e0654422867d010e0bac3d680b500260c141da83b3003e1dac35a80ed0df2161c36187ad02221cbc0b383d70b1a224c00086e10216073c21386170f0a008200fc01f073d002638280090d5a038c00082a9021622240dd886f0f0a1d12010c3950281007e34687ef0e5e16fc04186a90bce06ac437843b050e123c05682ee802b001c3c580030f4e1ebc0c682eb0f5a041400983dd11f2059c34680150f6d0046007878b00061e9c05a87af031a0bac0108013003e001c04181050f5a002c3db868d00221d2c3468305070a1fd40cf809f0fde1ad44af40218f161ebc00180070016003c3d3818d05d6007c00987b70f5a04440428087073e1c140b483d7060a041c00087ad0e961a342c3872f06ba10942f281cf0ca5007e00187a70f161ebc08283dd031a001c346801f070a004200fc00f0f161ebc00187a7020a001c0c683dd02ce004c17587ad11f21edc2c6868d0e0a0c143e684ad018d002e007878b00061e9c3d7818d05d61eb400380b50026007c34686a90106188c3c28787004e1e2c3d7801f0116001c34680130106188c31086a90dda2c7c5a48419146208c400189a10f4e02d449583db031a0bac1e085af093220ac0078ab709f22b34498842f020a005c15989ef0eae27e434783e9008a1edc3a584210662002c0108bd30e46004421087ad060a0e143fa819f0e5a25ec20b825912bd002e3c58003000e1e9c3d7818d05d61eb40078ab7146208c44d080b512560f6c2d7849910562b344988419078213e4217801f020a0acc4f789f90d1e2b041f487b70e96004c045868d01061e1c3c286a909ba108400b8331008a1bb458f87570c462d2442e839f00161c140b38b09060a2ebc049872d00522f4c2b0882f08760d3c39383fd0176105c1e88077096a04a42fe85fb067e1462013c76b0b0e1cbc06386250bf6105c43787b70d6a0d14076402187562c243c58a3100061e9c3d7818d05d6268405a892b07b627e43478ac110ba2ebc049401f801e1e2c00187a70f5e063417587ad000e041400983dd11f2059c346801f00261aa4003868d0f16000c3d387af031a0bac3d6810507ba059c47c87b70e96163401483050e0a004200fc7b7002b16340bf40118f4e161c18d872f064201ca007c0070f161ebc00187a7031a0414009868d004200443548bd30aa20054313825b04ba188c2d6817d026e003a00ac78b0f5e000c3d3818d020a00840088bd3116a12bc00382eb002a172400f8087010a1c8c09e810d063a125c0178916802b008400580148043001c3c580030f4e1ebc082818d05d61eb40098111006e07cc0f780270c4e097c40c825d049a11bc010817d07ae1e143c383870f6e020c24380e70b0e1cbc35a86f10d3e1b3417080ed0a22144c272834502a200b2013c78b0f5e07cc00380030f4e06340828037004e02143db80210ed6161c39786b50d9a0b842578127043219ac123862f07ae0092013c78b0f5e07cc00187a7006e001c0c6810507ba05f4146866b03aa08643b5872f024e12bc36687b6804b04d40724021821a1302008c0070f16000c3d387af020a1a3401b818d05d61eb400986a90022189c12f825b04ba16b4311896d0cc6) (q (ReplayFast.packedGroup 6 0x1ebc00187a7031a00041e682ea80030f34003878b00061e9c00080090f62002c397868d05a21b143b585870f5e063408281e1095e1da409883f907161a6c3db800d003a049c19b8004801b000c3d387ad0f161ebc0c681050026022c0af88f902ce16343db400b8f16000c00083cd0f5e0bf417d87a7031a0414005802b06260c3409340098f161ebc00187a7031a00241e682ea80130f3400485690f161ebc0f9800f0022000c3d3810500021edc006800505fe0c0400540058f1628c400187a710ba268405a892b07b6004c3d68007136a18dc360868f0e9605240a689650f1217cc5a48b99046216bc24c882b0aca0f0450180010d8a2f4c0028083175e011c3c28015030e1d2c35487870ed60444076872f0af21be437b810b00fa073c2fd8326802b2ae400a86a90f0a1d2c3c3894b04421be437b868900f9005658f84f9158216dc20d85c1008a1494501892b0c6e27bc35f40058026000c3d3814902a212a4002814d12ca001c3c485f30aca0004362878b016a24ac3d7810510ba2684518849d07ba27bc05289b503822ebc31b86bf123624dc56185b708360fd43d080450b822c7c07e80670c0d00360048011001e2d243c58a310462000c4d087a7016a24ac1ed83c10b5e12644158007006e0004362876b0f5e04140c686410b0e2ae427c813100ae0754017812b06ce12bc36a857d0b0a0d6c1b2855117a6004c3d687b70f0e2e64501885d0d521e144da86370d821a3c56085b7083600340418263033e051403180ee801b2b0400986a9175e1bdc3c380070f1217cc2b280010d8a1e2c3d780030f4e063408280b510ba28c424e88f9034627bc131812f0d7e220429280fd008a00ea004c3cd0f6e000c3d3801702a20524009878b0f5e1aa45188231134202d449583db0b5e126441583c103ae2b340078b4900222e643d680010d8a001c42e85f30f121d2c254823900362ae4498842f0012021c04280830c3200545e98baf008e0df44da86370d821a3c00680948013000c3d380170292054400887ad095208e43c58a310462268405a892b07b616bc24c882b0782075c5668013000e000436287af020a003c00d8ab9126210bc00287890be605344b28b490ed62e642b28a03006e063442e88f907ba27bc0b380a5136a00645608637055e079435f88e906ea24dc47782f90a3e2c5400488e7174614e45e58117178e2ebc5db400d8c36003200dc1870e961e1c354876b022203b409e872f0d9e1be437b84a30216110444084170f0a21d420f401780261e2c00187a70f5e041435480b5000e00443b587ad006e0004362818d025604c43208367095e15f436a87b70f0e1d2c37c86f70f0a055400b8083002a098c03e8115105e19a42468742802f1aa43d687af031a23e41ee826302ce220401f84b30d4e0a82007c00700221dac3d6878b00061e9c3d78105006e0004362818d00260f2c045825b0e76057c16088f902ce05a40b5883f009e227c3cc8017026e003c03a87b7043a16343a5887b022a258411140178f5a1dac3d3812b026219041b384af03aa161c28c82230a7e16444b087b680231e2c00187a70f5e041400089090625003e3d7862f07960f142b74001879a17143c48000801701b43d7400180161edc35a80130f16000c3d387af020a00043d8818d05d61eb43c3800f03e6001c3b58037016a1aa400887a70f5e04140c386a90d6a1e1c0f981ef006e063405a816902d60f5c237843d03be19ac0df81d50da2190434d838b0e2e105400b808310de1e1408c4017829e052c3d78037031a010434882c705a604ec011861b01fa19ea008c7f50302067c041878504c61b440ea80110c4e11bc44b85a90daa12bc01288da8023001c3b580030f4e00dc3c587af031a1ad400981050302020c3fa819f0d5202d417587ad0f0e1e1413186d10b0a0754042874b072e19ac18282530aaa1acc1ec89630c0e17a438d825910de23d41e8400f800e002c3b5878b00061e9c3d7810500021ec40c682eb0f5a02d400986a9001e021c04187b70d6a1d2c00a80110c4e0974126846f048e0e1c0cf8607082e03ec1308595022a0df43a084a902a21c82008c0130f16000c3d380b50f5e063417587ad020a1aa400780830f6e00543a586b5000e061c00b80130f16000c3d380b50f5e063417587ad020a00043d886a9001e020c3db80150116001c3c287870e96137400586b51692021c55c8a310462268449583db0b5e12644158acd12621dac5cc83c109f200dc5018167014a0f5c4f78ac10096007c1b38355022a2f4c0d9843b00221d2c35a85f3030e1aa456681110f4e0c144b18baf00421db414284cd0b3a0254570801b042e06f2010cbaf12c617cc56688a900f608e425d859d012900464da85190e0a18dc25781e511b601140a48baf0021007e3c587af02ce001c3b580030f4e00dc0c681050e42049c03d8151095e12a417840178fea0e5c0cf83050372258c2298269082e25ea00ac4150e5212d2008cb49036606d411c85cb08ce02543ac827f08862c2424a80ac801f002c000878b00061e9c3d7818d05d61eb408280b500260f7447c81670f6e1ad43a5858d001e1d2c35a87870f5e0f740b3818d11f21aa4182895f082a00f425a84b30c1a118c3c28154801f003c5a4825b0e0a000c3d3878b0f5e04141ee81670026063417587ad11f2) (ReplayFast.packedGroup 0 0xf561e8c3d480010f121ee2000c5c50f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800082008008000000040001000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800082008008000000040001000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800082008008000000040001000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 156, 174, 207, 219, 229, 235, 251] 0x800082008008000000040001000000000000040008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
