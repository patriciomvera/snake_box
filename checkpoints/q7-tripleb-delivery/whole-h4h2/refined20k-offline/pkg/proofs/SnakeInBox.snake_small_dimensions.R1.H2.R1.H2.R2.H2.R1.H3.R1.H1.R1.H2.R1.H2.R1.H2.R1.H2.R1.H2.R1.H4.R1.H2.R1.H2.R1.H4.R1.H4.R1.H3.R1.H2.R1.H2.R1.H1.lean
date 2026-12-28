import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1161f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1d239c728e3)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xcdd94242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x73066)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11d88a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x20238440861)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023c4768d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x122814)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227448821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdb5af24a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x123816)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc4581300)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xced96242)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc48831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e891) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xcad8e240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd9dac248)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746689d)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd0d9a244)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11e80c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e821) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x121892)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f897) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdbdb035e)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc51833) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6565234)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15a29416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xce595242)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xbf57723a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744c821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xca58d240)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb255d2b8)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc357f23c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122894)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e821) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x121812)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdbdb024a)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x123896)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc4d82302)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63857)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1b23542c855)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x116a2b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1662ac51883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcb58f240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12589a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd2d9e33a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc3d802fe)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x1622b448831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e88c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6d05a)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5563234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d452825) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f88e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101652c80cb07d604aa200c2570d0216c42d443ff8d0227c44eb43ed94b2173c32143e182c6296a1ecc2e105ba0912097c12f14b10f2e3fe87ff0d421aa44f589e714da1bb41dec6eb07490ebe3f88b110fe90e9640087fb049d0e76432839c85370a6414d823c874707ec41d839d90d2093a14bc757121e2382145c819103a090a144c297052a08f20fdca5d106e07ec41d4285850a0a0411e427185160a2411e426f84de09c412243999e163c6a17ac2f51a950e5e17a8d48872b0bd46a3439385ea35121c7c2f51a850abe1578c5e871b0abc62e438b855e316a1c4c2af18b10e1e1578c5685770aec62843858576313a1c1c2bb18990de615d8c4a86df0aec62442c1858230ca1b5c2c118610d8e1608c2e86c30b04616435f858230aa1aec00b18450d6e1758bd286b30bac5e8435185d62f3a196c2eb17990cae06e8bb085970b2c5d0432785962e7a172c2e517250bbe1728b90857f2e0c17782bf16e90c961778b708643284418dc77111f90a46148823c862b1724325430f8c9e16dc30f42fd8b16163453642fb8eaa243c3c6404f809e08f217bcd5d0ee6357a17acd3f00023502095c12b14b10b9e46788d104850b1e4c68906858b2ea42828baa80e301c452d42c1984e095c61442bb988a311c066c5d714b2033452d42b9986a2a8c61b40f598c2318c07a810114ae17e452c42af98a6096c62a40df982a304c54e8bea812f025c5ff400b8016303c5ff82a500160b0c1758c0f01be2f0c5e98be300160bac06e8c0f01be30445fb8bf917d62f7c5e882f517810a9654c8bd681bf2ffc5dc8a8d1775002e17b80df05d62f541618bc705ce2edc1658ba705720abc15d82c1058a0a940058f191e2e2cda005c00b16890a961528b52858b0b145ae42c185822daa15dc2bb16f50abe1578b8a85730b1c5cc40df85d60b0c06e82cb05ca2f9c5f48bd717a62f0c5e28bbb17662e845c982fb057e0ae45b98b7516de2d8c06f8b6085f72e0c2b28b7e85ef0bac16180dd17f62ff45f582f117c62f4c5e282f597622ea45448baa85e32fac5498bd685df0bbc5af825116c10bbe15c8b6285d72f2412c8bca858703741738bb481bb0bac17782c3057e0ae45c28b8716fe2dcc5ba8b6f16c603745b042ef85ca2e52175c2cb17450b9e17382e5058e2e5a173c2cb17490b965c68003171d0b2e5cd825517390b1e15782c317110abe15d82af16f10aee16082bb16d10b0616282c116b50b1616282c71e2e3c5459a42c780162d0a162c2a516a10b0e15782bf16ed0abe15d82af16cd0aee16082bb16b10b0616082c31e2a3c4c59942c380162d02160c2a5169d0afe15782b916c90abe15d82af16ad0aee15d82bf1e263c4459842bf80162cfa15dc2a516990ae61578b5505720aec7878f0d16590aee0058b3a85730a945a442af855e0ae47888f0f165d0ae60058b3c855f2d2c152ca53168d002e5278b388013002456b800a850f002456a800a84ff0024569800a84cf0024568800a84bf0024564800a800f002455b800a800b001453e800684b7001453d800684b3001453c80068007001453b80068003000453a800284af0004539800284ab0004538800284a300045378002849f29545288a68848b294c5278a668487294452a8a64847b293c5298a62845729240054225948e002a110ca2d0015087e515800a843b2894005421b935e002a10cc9ad0015085e4d5800a842b26a400542139152002a108c78b000d083e3c4800684031e1c00341ff8f0a001a0fdc783000d07de3c0800683df1dfc00341e18efa001a0efc77b000d07763a0800283b71cf400141d98e76000a0ebc737001507562f6800683a317ac00341cf8bd2001a0e5c5e7000d071e2f280068377178c00341b98bc2001a0c4c5df000d06162ee80068307176c003417d8b42000a0bdc59f000505e6294800682ef149c00341758a4a001a0b9c523000d05be290800682db147c00341698a3a001a0a8c51b000d053628c8006829713b4001414989d2000a0a2c4e50005050e27180028253137c003412589ba001a091c4d9000d044626b8006821f1354003410b89a6001a082c4cf000d038e266800681c3126c00140df8932000a06ec4970005036e00384950009036600384930009035e003849100090356003848f0009034e003848d00090346003848b0009033e0018489000102ee0018487000102b60018485000102ae0018483000102a600184810001029e001847f00010296004847d0015028e23c8008814311dc004409f88e6002204dc44f00110266110800481130874002407d8432001203dc215000901e6108800480ef0784000407583be0002039c1dd000101ae0ed800080cf0764000406583ae0002031c1d5000101860e7800880bf0384002405d81ba001202dc0db0009016606c800480af035c002405581aa0012029c0d3000901460568000809f02ac000404d81520002025c0a7000101260528000808f027c000404580fa001201dc07b000900e603c8004806f01dc002403580ea0012019c073000900ae02f800080530174000402780b20002012c0550009008e02880048043013c002401f8052000200ec0270001006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028017000d004600080150005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x11fa163c20904160b1a187c30f14ad0bee00282fa8c4330542c28c1288f70fbc004832308b611ea30fc54f15ca155230ec7310012267c4518a4a88032334200461b8c8e296230cc64914b1185e3258a588c27188452b42ad855a29722fdc0010e8911d613389b084ff09fc5174287850e11d2182c30514bd14ae12c852a8bf320e452e41e38002078a2f8c83b14b9138600184e08b53095c05742ab85562972158c2b114b90ad615a8a5c85670acc52e4223800a088a201c267080504b60968a588237046c52b4115822a295a08bc11714ad046608c8a5683a7095c2d4418b8316296a0c6c18d14b5001e00381d2831f063c52d45ef8c2e295a2efc61f14ad0d8e30c8a5686a30a1c51f42e584aa13ba152c00908f502061b18081183a304c2c28c148103177c1a88bff054a0d445ff85df01020b945f88bd9065a1664162832705de171c1928b6d15022dba152cbeb17de0a94172408181022f5a268cdff09a23802089c11314ad17b638685030aa117ae64b8657193117a619d823c88bb002422e847a862b296432783148bcf21f44428a6c8bcb263c2f1c95f162e255a2e3c5c717010d461a88c068b47168c76f45e18b463b722efc35118110b161628bac8b3316645de45dd8c8a296210ac98312c208543f945db9d76264475e42739b5e09cc6d845d99bfe21ac70045d78cca056c12785d5800a09122e9cd25038a348a2e8ccf919ba33522e6cdaf100636c22e5ca5f15220c122c8ca5d07b2156652e827906160ad229fc3a50b22093a099c13314b112864f589e714d90d764cb84f112ad0d6622381868633297c183831906090cae1f980e9077d0be62fd8601048507160e28a5a82bb295c1e2815d02290bc608781250f850bae17c886b14b90b0e306860f04850b0612884a085771824301824285731e444b687cc855f1aa457886a481bb27bc2da86a0812f0b7c16d8a6a80170ae42e582af05760b2c62182c106b20cac00580dd05860bac6118c13184a0bc404b8bd7182a14fc5d5409797622f1404b8bd7182a15645dd409797a62f045e88be517ee025c605432b86562f7c1ae80df17e50d661ae80df06b22fdc606800b1849172e07a8c6c8573320463f85cb18de0ae463845cb859630fc1c2838d06d703d463542cb86d6172c1a88c0d05960d645fc45cb98420d446038bff183e305454f8c1286a30b2c5fa8bf305e20b9615f8bda85970afc1958be0857f0d442e585cd05960b942e382be8b9b0b145d745cb8b322efa2e3cb7d09962dfa2e1cd31000e34ca2d9cd6b000a35b22d7cd790f2a35ea2d3ce39114a38ea2d2ceb112ee3aca2d1cedb13fa3b622d0cefb050e3bf21adcf0300123c121acc32b17ca0d6c2cc82c317850cae1ac85a1058a0caa2d0c5991781061e0c38a5a8b3f27bc2de86a08b332ee40388bba8b27304c60a85990b26093a2cecda91b7a36fc6d78db11b462afc6cd459b849e09641224597840608dc0f145958b9219222c8c7530f991636000822d0b19163e402857a8b1b07ac0f1458b89fa1aaa2c4c5bd0d4d161e74783a71d2115ee405824e8a6b297428088890a6915c629784a7094115b641084f909dd15762ae85508ad714b429782428acf1e444b6895c8acb0fb4121456189fe0954410850708ed150e4f886a28a833a3c1cf8e908a7306240c186a28253296432385210252093a29aca5d0a4a2c7441e452991c62c3447245278a3e1bb42174525906a2972291c15d14d5148652c84db030a191a28fc6f10dea0e9228ec27704ea091228dc069048914664ea8b1d13b90a4614682908323064452d451792b22bfc4b0407b859a01ec169451594ae03cc1e781148a2322ec45e82428a1f186c52b41bb94b2060c0dd86448a1715cc0a885098afe093a27dc0c9030d13c63cd879d048513b61a6834b04790f361e283cd14d505462b981510add13ae41b8a5c89d3108419b841689cf16542cb8a6c89cb2444486890b121e093c2c7859114d9138e74789131d21137e1ce82cf09bb220c444824e89b7190c52c419b99d2066c67544d980aa091226bc483120d1356770844d1dc5134e3258adf0c91134643c8873049d04c65528130899f23244638242899b1e5c3e244c7993a32ca25dc5810b06120a25ccae10af1129641f8a5c893f1dc44cd840e893b05d40b9854a87530ea4535449b94b204d4553812e893324045888904892f173c47e44958ab615942aa414d829a05bc2ba44939d8a099c76344919bfe0b8c700447d8b9216042c1847c891f17dc4ae448d9ba6379a245c5f7132e1e4422f425f9c8e097c7244489932e258a243cee5090d114e2298eee890f114c776446f88de2972242c90d121629b2200c5f10b9e1002241ca0b13fe29b2240c57515be15da23fca3714161ca4525447d88f223f448d8a0b14d911ce2398a5688f323fc594890288972294264844a88ef14b4277447383a2072c30b44718b72093a237c2b115720aca22fc95d1656256a1cdce8f07363a4222cc7c5162a1f0a229cee904fe3baa228c6930d22090a220c8250881113e51a8a4a889715bc5758570889317dc4b144419046090a09ac13514b110d60ba81c7049d10be3fe87ff14d9108e2a68aeb0a95104e52b861915f2185a208cce9032633aa207c7ef162a1fb2205c75913da237a1d1c3a314b9101e52b870f0bfe295c25a89750c31) (ReplayFast.packedGroup 6 0x74a3eacdf71c19081e10381e28ecb0e9412787650fed1f4e3aa87c88f870d8c08885de8f7b25a44b98a6c8f1b1dc44c687f685d70bac122478b998e33723c4c66f0bdd1e063c08b0f0f0f13044cb87f28f0b25d43c1c7c716121f223c0c4c1132e1fc224fc4c9093d1dfe1d2824f0eaa0ae23bec5b70d411cde25887c70e6e049457185528ef713dc1724779810e297a3bbc8df0396239a3bac96d0eb21d7e3e281230f991d1e258857f0aa51d164b688b10ddd1d0e1e4832a8e8329743ac89fb09d51cfe25a897d0f890f761ee83be8e77223c25a873a8e7b15fc21a473b8a061c5c2a645f38e1e17ca39cc0cd11f91cde09281230a9d1cd635081730d4d1cce2be84fd0aa11bbe36e86ea810b1ebc3d488e68107020c042823c8af715ec37986f70e6515ee37786f70df21bcc2bd8a6c8e672034127418b83162a940c6472f93061cb64b389608be717cc38346d988421b620f9ca5d03e60b7415a455d89f21574312472b89520b02392c0ef047901be038806f0add04a63f687f103be04a2105c1e30b2e082c3f644ad895a0b02390c335066608f238ec607132e255a38ac16902ea15d2382c9fb0eb22382381c4ff0afa1542378c24f074a1d9c3fb46eb91ce23943aa86e98b76093a0ffc8e503fe237a373c8b5116e090a372c74f0bf51b8e52e85010d4a05e42f846e1887e11344ea46df82be02ba36ec90f1222093a36dca5b031e2a3c0c8413194b204c409746d993fa275a36bc5ff12de258a2f4c3390bd11b560f481e28da708240f146d181720462367c16314b51b360f681e28d9704e409e83d88d9303142d446c786920d1c11e46c5827204f412246c3867e1b0621084168d7f1ee43df88de8d7b295c016813d022d1aee4f688b913ad1ae611f824104791ade46088c304851ad646086b38ed617ea358ce0d1c1e12446f98dd51bbd166674985988ccf39a474246499cd239fa1c9ce5b1c5e0e4a323ce051c3119166ed8df48c87376c6f746419b6a372a31fc2f71b3d18ee6c58d9e8b87362c6d245af8b8616ba319ccef1a0518be6778d08870f0e1c66c462d998633622ebccc319bd0dbe1b78cb281eb03d464745d398ea323a2d9c0f51911169663a8c888b47168c3248e068b470e3c3238df0871f0e3c3228ddc871f0de43218dcc86f30c9c2e98db6864f0bdc2d98da085ef0bdc1938379071e355217bc2f71b190c9e2d183270c82346a2d1c59b0c7e34122cdc59b0c7633c22cdc3870c66336a1c3c3870c5e33121c3c36f0c5a32d21b7c277070e327a13bc0f506de322a07ac35f01ea31da13ac2771012203c13a859a8b4319740a985d688ef209427b82550d0a144c23b42bf857e199a177c2bf18060bbc2d28c1a86bf0afc1af85a11809124e24985a28cb3124c32c464d8c9a1962357ce8b1d411ab67468e9e8d533a2c74f469d9cc639da34ace631ce91a3e71283968d1b37f4709468b9bf6384a344cdfd1c211a1e6fd8e108d07374c6f4467d9b56370233ccdad1b8119de6d68dc28ceb0e2c6cb42f59a1e0bd2339cd1105e919c66738cfc8cdb32ec667400b801632aa335c00b1951199e601835e857f199c15f8bdc8ccf2f645f8435b9de60d6a1c6cef106b50e167798ef686d73bc477b40818102324a192c0811921002e040800b19290b2e1928c788103199c1b5838d070a02041658c408ccf0c9463e4661864a31ea1adcef506b5114e77384528b473b5c2d146599daa168a2f0ced30bc1195e76885e089273abc249464d9d5a124a2e3ceab0b8d192e75485c68b333a9c2cc45a79d4a16621cbce37072d0e5671a839484bf38cc12f85a71c81097e12f8e4e8c9337b4323cdd90c8b3724321cdb30ba736742d9c2f71b110e2e6ad838a871335641c443839aae0e0a2d7cd5306f10bde1c785af0b66354417b8d608b6716cc6b745af8b5e35f217acd2105e90d8668f8360865b347419645c39a320c9a1c7c641071e170c68b85d31a4d170e2e18d348c83340431fcced0c77335c319ccc10c5f32c4316cc9b070f321c1b7c0f518e50d7e60c82ee81eb169407a838706de30e460b835e81eb03d463245a5980216865ec8bec858b2dbc162439996da0b121adc39906b61684780435b86b63c221ccc3990b4a168477f45a586b63c1a249c4931d86169475c449389263b322e3c5c71d82169475b45c789263b2a2ccc5991d7e169475a459989263b221cbc3970b4e39121cbc25f1ca50e561ca85a71c850e5612f8e5087270e4c2d38e3e8727097c726438b87160e4c17b8d68872716cc6bb438b8b5e36121c4c38907160bdc6b3438b8b6635d21c4c5af1b050e0e1c1838905ee35921c4c5b31ae50e0e2d78d8086f30de41c182f71ac50e0e2d98d7086f316bc6bf42f585ea0de42e98d2e86f3170c69e4361872e0d842e98d2c86c3170c69d432d872a0cb42e98d2a865b170c69c432787260c9c2e98d28864f170c69b4325864a0e2c0408c3d07050c9607a8c6885df0bbc1c4837906c230ea177c0f518cd0b161968599058a0c9c17783250b8d15c646185b50d02074a27ac2f909e2090c2628570815f095c07d80c5015d13be12a84f509dd165652c864f0b29165e00085968c4f095c19a80b5015d15b612a856c89cf0954296856c89cb09442b8444f9216243427384e481f3095c07c80c7015d0026004844e8c4b095423b447f8012))) (q (ReplayFast.packedGroup 6 0x4ba527c4c90fe128be52c80ff145d119e2338a5e949b183446489569497295c08d8a8302310c6e4c6831a949303b4078823c948f263c522c2bb12ad290e2de896f11bd0226044824494833374679498394ae12d44c14411811a1ae2004c7310011066e0cd841114d528fe52c85c91336177457e8618947b27bc4c94a3984fa10fc27445f591661b7448245878bea139227dca5b088e13ea1d4ce8f1d22161c1d44a3799d226bc6754a33940e39c2517c3f302551ce639c85a8945b0b4c55d82d089b3046401184d890671dbc4194a2b920e2bd44804a298e1a140c2a64a278cfe27c44f04a2591121b74511c00305da0912510c9f10d41287e001824e943b1dbc2fd415993de27820aac15502b2025a50dc97512c528664b6891e8643266c190492384861adc4914047808e02bc52d4a17916628444f040b7816e27bc35040ef8b7e045a05ec0bd01de16a2509c5cd1b711d7e3e6875f142528563ac896d0f9a1dd4509c201049d05960b28a5a90df2964391886e87830f041ee415b911e225c52e82790609054e64b8c9902a6056c12245098afa142202cc11300b204524a2c4c90ae51b5605e85a88bfb09ec10486d481330264122453b8a661542256c53b0bfa131425642ab94ba0aac56082ac84b7096c127493d911a2254536475b94ba27c43ad493b8eba25142fd468f94ba12942fc45db92761a3a1c9c93d12760e4a2ccc5db0b31169e2ed85a684bf24ec12f4661873219822d7c8070b5d0bde1cc8807058a0bdc6d24383900e0e0a2cdc399058a166c6844389900e0e2233ac8070ce90c961cc832485970e6416540f5858a0e6407a4081873202021c7c2c5100e0e641c78dee864f0e6440382c5064d18fe1628399100e18fa1c3c399058a0e1a1bcc2c50732201c1bc8dca8b670b141cc85b2941f0b141cc859b1a050dbe1cc82c506dd09de1cc82c504ed0d7e1cc82c506bd037e1cc82c501bd19b6005866c8c9b176c32644938bb6124a32cc5db0cb1171e2ed85c68c97176c325469d927a1a7234ac93d0d290e5649d8394872f24ec7138396941324f472f4a07927a39821a8c89506a1280e06485a893ef08f41488209059926a638689a88047044c011811893eb29740fa830b04f20ab24f4c08d011e17a24f1ca9b0361270e2978609058126de52e8243134e1d3427549b58a5e182439549ab8cfe296c0e08a9b036112ae25384ab14ae0f244d549b38ba232fc66349b192ca25ac53649af8dee1bcc12749ad849e1b743b38902935703cc08949a98e4e181c38348278eda209a2f8c5f9161217c24d3c81f1042090a43ac9ed10e9269652e827907b211ba13acdaf04ea36c24d1c4c913361fb2119c22d046608f238eca3b0e39268660a8585182526762998bd6909f29746eb8491109d264e45986dd11c9264607f898b838206c24c3ce9b09c5260e38b836292ff0b141cc8277098e0dbc2f58c8492e729640e08969819604ca4a4c2731b46361c6c7492b88a6195c243892a928f0b0c4ab49458f1e1e4c12149438f222572494c31d04f20b32335c96d12c1002e1cc866b1286320c49f89290015250e192800a927f210c637493d9caa234c72b4399986a16fc61b42c5858a12dc1cc493b9c56225c714492b9df20d6a494c2cb0101249e079863187d20efa2b7c5eb18e1126e0438a5e8297297428088890a4905260a581490add00fe318814f007e126a368c1390da10fee1fd83eb12c121e643c8904924b16ec491c74f11bd2486106831d05ad247e12786eb0eaa083c3e6491d8a0a140c15949198afe048c2a949158afe12c43a3890995c6153a47bc5810b0629b23adca5d0eb6140c27544a595ca129247ac5050a0611ba46dc20103ee17e246cc24f097e142a46bc31d114a0e943fe86f091ab034c06b85bb0dd6075435348c387d60efa45fc82912da1dd443b48af8e2e12d421148ad863a265c3fa48ab92ea1122454c7711211104e52b897d0b7a104a453c7130aa922763898719085d1f5e46282430b8a23f449f87d6910f07b443f4885932e13243f648818f8e07dc3e240fd94b2010452c83f9019603f409545c184860aec2e087d6838f1a840e386a48efb1c5c3be487f840a078a43dc1890bb921e60f788fc883310ac20c84168b970c742e547d3874a1f4c1274877874a093c3aa87cc90eb22cc4ec4873887a105a438c64f049d21be328861a87373a6c74e839b10db39e4741486b846608b440b47498e9217ea432ce831d2d217664b814f1931216e2f58c850b49214e2138286909f377c177cdf31c110afe3518aef0d49037e15f80df05dd213664b8669193121264a9894d13ad210e64b8141193120fe6ff82f31c011e0640087808faf0b9c3eb483d94b2172448281d10c2d20ee0e785de907339b4741417394ba05cc2808542906f0dac1c64835992e199464c48338ee60b5a417c8cf104d13766ff84dd1c0105ce0bc81730be120ae4ba8958905322e43ac896d0eed209e3a685fa903b08ec11a823c902f057c0b0823c902b1fc458787f2902312fc3f8480d8312075423c448b92ea122a405cc970cba3262403cd4d0eba353a402c8b912da16ec20545ab8b56074a401c9db165627623fec8a5097e0eba3fcc07105991fd645284c90fe11fae2dd891111b91f963ac82b88fbf074c12147dd83961a9a3edc1c907ee0a923ebc2430b5a) (q (ReplayFast.packedGroup 6 0x121a5bdcac91b9d2de65a58cb896ef2d2c65b4b7595923742184ca5f061229ac18b83048913181c4b68a3b11721e442444b738586258a5b8c88f096e15323a0c88f0e812dbe3b386f115c21fca25cc4b90ae92db61d2881496d7227c26287ec96d312c427045278ee2241a1dec527077a10ba2abc5310a12155a54bca9706092c4e2e4891116252d9e05a85a896cb0de434f81cb03062c4a5b1c1f703f61fd444b83049207227c442437983120754481432796962b244ce83270c8229441bc492b89aa19644954b61810e297a5afc5b50d2904a6264815102512d765a5899d0b66131c49f836e8bcb23142f2462f8c5e0cb25adc97712b12a464f78a9096b325b445c895886530ca41524b5794b6032c36d4b55888e296a528ca511b35135626a8a5a8ba3338c2e84b538ff620041d284fd16a310d43ee4b17947623144ee46d9884227f436c8b2913b51f762a88adb0aa91f2e0ea87dc8c17066452d42f185e2049458b87ca81d7182c0758a58886b1a8421a86a4969f02d43644b4d94ba1d4c5974b4b995a059465749b399aa33844d94b49888a0a9259cc4c916712d1e236846513bd2d165198e868e4b25d42474633921e239a07bc0f70e49017e31985ae80af015c02f86da9687190c3234b418ece1fca547c2d5151e0b5a59fc1df041e28aa59ecce9032a33aa520c199197e33ac6638a40967707841088a2a9673229418e899b0ece28ac10787ee817302e408b4b37912e0c1259ac99d17fe268413b435f933a0d7a599ccc919ba1f0a598ca091b4d2cbe52e888f0a061492596c7970f32090a595c23d00da0b32592c96d11cd0a8615082d69643297c2308ab286bf26841af4b19931e22c44ae4b1594be2a6c182460d8f421e8c2a641d38c1a074a589c9031626241253fc5530aa22984018871b02250c261848a7e961f0cb46798d0684b736bc12d8db0961b01741224b09959a1dec37087f8958301340c342cf859a2b041674afd95fa2752583c84f14c500ee156803b05692c0e52e850315fd03260648626865b281c19645af940e16ba1b0ca0706c119ce503867285eb281c17a4327940e0c9a31fca070c7d0de6503837895ff29744f884ea95fb2c144ef4afb94ba09141ec81f1056513ee27d815f14b52be64d786da95ef09ec57ac1f903c52bce4cb82bb12c52bbe462898d12c101562f483c7077d014e02a805302312bb65188a3511ed2b9e2818a84850f107c1434ae58ee6080c4d14a45932e29121c8cabb03fe0754127402b81960e42013c02700560b3201bc2d7006e0b3256ec291047a1ae43694ad9911e12d42a64ad793e2206c4ec4ad58a621c343834ad389861f7a52acc970cde3262407cdaf101e36c23e1ccf5197e18b22efc7c314aa177a47fc8fd164223fa50bc9ed142d2b46002824e959f1c6c0e281b0959b1a043428242959729ec56c8702940f345438d8d128103281c0408aaf191902060408ca4955f325c64c8c85155e320a564cdc705263712562c9ef0d411f7e29b872a8d6f1adc3ef4abf8cfe27c428185bf0e1a1a8246ec8dd1642237a55ec4c504852aee4708b0b11c92ae652c80e9025504fe09f813b14d52ade27c82e4956b258457d8956950b27c438b868115092ace52f8279063a29f2554cc710ba6295c6508ca31086320c2d2461b94b20714264861a94fb297c1138a7c954f0f141ee4a9594b20aec26d45d99c12382c2ec8deb0c852a3652c8449932e1122149c29314bd139605584e494ff0c445354a7d86160c1239fc74f0e7d14464d3851094f713fc2be855293e70d0c1a289b489cb0be4272469d952a06c213fc9f304fd19c63388ce119a91a564f788de82df27bc39a40118a9e05bc2a6400d801a00441488203063a0b322edc5db0d390e5e1cb869c87070e5c34a432d865a0e0a192c3251949281e0408ca68d3b281c34e438b940e39ca12fc25f1c0a387a1c4c389100e0e2c6cc4a5387123652504c3891b25097e12f8a08872b388c1ca49b5811a29f24d4c0d314f526563b18a528a2302ec28848ab931e231445548db8a6226a2443c31d14bd209e11a8281110d02f64478a8c8013265400440b1816202f2023c04b008d1b463688a5680cb1e3c413406380ca018c14f82d6905f1e5c41747f5863a1fd23fec31d0ff91ad641186b4901327b445989d68bfb0ccc10486cc846f08dc53f45878f3226d2117c22f068617f228ec4c30b0d096e404851d101e096a2f8c33904f607b42cb44a58be229720fbc1f714ba080425288da954b0ccc14682090b19174e33085d2954709e44904aa1890a113c3898550953f28444ef4a9d92ea22023e2c75912da1f1254cc34315270d1411e4a918cfe275a546c50315112a2e25887ca95131d644fd8840950b16c435048759036284443a4a838a062a0638b859e94ff0d0c43f48d19c420e521ffc8d107fd148652c898f0a4129f6047823c94f71b742dd88e094f316d40e949b5898626d20c8ca5b038203140c84a7789861caa4e1c4c3138529d627c862490e7058c4394a73867a0cfc11e4a718d821b0c19e823c94df1d6439f4a698bb61a52533c27706de131c4218c8294cb3824531ca091c3a097a0c5c18b14b529862a88ad90aa521c6329887094ab07441274987930e192a529c6e70e9617ea288c5110ea217ea528cdaf157e36c2323c647072504be53583e5027e) (ReplayFast.packedGroup 6 0x140c043853307620eac1da83b7131a223c39589a704ae26d40f18773058e281c3eb820f074a1424399871b08e90ba612c858e843705fc40f8821011e023429983b107d62b7452c82570576269c278872a808f05fc14989f1011e021c29982e907620ed44c688c5008e059428c89ff1416296c40b859703c61dcc3c881d9140d082e54284f4808f05fc1d883b7008e06041db83b10b4605fc462881f10420a4c28189f1010e0ba41da83b3131a078c3b9820b0a3227fc5058791140e107452c8af3110a229418288970435011e4da8257016a16a44d380470b0e296221ac7190e2629b210dc89d0f66108a105c293076a0ec41db83b3131a1a0456684f1098a082c4528305112e2df20c0c17f05260ec41d583b507660cac2cb8a59136a095c2c389a682ff27c4174817f02ca200c04780870a660ec41da898d118a27fc50589d714b6254440b815f052206040f18773140e0766281888f122a22743fd8b5082ff27c42d1808f010e0ba41d883b5076e0ecc4c6817f03b216fc05a89b5086a254451889530522078c2558773140e140c4f889bf083a1a8452c871b0e262b940d8889b0c36086c24144ab833a200a21ac2e913e2231404383b7033a275a0ecc2e913e2021c1db84ab02fe27c428185a3011e021c29983b1076a0edc1d9898d03b225444a989bf083a29642648435052209e412b85a914ee033426d81c503621c6c447855d136d10d60bf85a3131a0ecc1db83b5076227c428181d912a226fc20e8a590992254c50589ff118a021c2998435136a095c2d480cd09b607140d8871b111e161c032855d048512ae0ce8802886b296426489510a060ec41da83b3131a078c1058773114a281c1828897113a1ffc576853a883b296c04780870a6626445a7871b136a0a440e381e30ee62d4c50341d9876e0ba44f888c5010e275c0cec8c50a06223c0328b7c82ff296c0c080b507660edc2d183b507620eac1958a590c62231428189f1011e021c29982e9131a130c4a8895302fe06c438d819d052209e42d48a77019a076428189f1137e223c48a841c83b3200c47e8acd03b2223c57f419d8b460edc1d9817f03621c6c2618935146225441d883b5075618c418e850313e2021c299898d0b2e0c144da88970b5214ec38180cd0afe17d42bf831d060a225c1958a59137e12ec21a8b6310261d4c55987cc8303023c1d889b50522165a0bfc4c312a628c44a882e907620edc1d983b5075618c41958a5909560c74462850313e2023c0438533131a07140ce855b052209e412b85a914ee03340bf818109b612f42738803107a23f4566877303b2137a2adc19d038a0c74318832b010e14cc2cb865b136a16a4066817f0302185c166877311fa11e410c84ba89bf137c34744e78a0627c44df888f136e11d42ad84e689870ba41d883b3076a0eac1958a59118a140c4f889d707fe1a142618279111e20ca261c5a3076e0ecc26181b1036e23144f882e913be11344eb83b1076a2a9c1d583ef06562964564831d0a06021c447858717021ce45be48338b0e26da39cc097106620ba261c8c513e20ba44ef89d70d0a0ffc1d883b707660ed41d58631065629642558503011e26340e28739052209e42d480cd0986140c4f886090f3d130e26d84c30f3d1ce60e2844d063a0ecc1db83b507620eac1958a59011e26342cb8739136a1dcc2d480cd11f220bc15d48f989b6130c41782428f3f223c4db4739804e0b340bf85a8895723144f883b1076e263450888030956161c56644ab80021dbc39c89b48583131425582c08cb7223c23aca610aa612dc08942e994be283c14782e8883b07ec5a842e985d2296a20ccb6f049d0ba64c683b3076e0ed41d885a31696231428189f1111e14cc0438915083210fc5648a39082e107417480870a660ec41da83b7076626341f98991169e1c6c4da87910002078c5be8773038e2d4c50342e994b2161c5c08b8303f62d4438d81b1038a2e144c68b4b0a66021c44789f10a0629642c38b81076a0ec44628b83160607ec17488c512a224dc30687a30f3e278438c85530976142448b847485d31d34252843f076e0ecc4e08a1113fe282c47c888f154e0fbc2cb8a6b136a0ba412b8a2d0cb626da47cc4c9113a1fd4503877311f22c2454a4b85933a27844db89530ac220f4127465b80e2139a23ac65b08e92e0e4e3899d134d2e063408685136d267612b85cf133a26d25bfc3b107560ed41d9898d065629642c3824304ae173c4da820711f92df656684a90b0e108c52c871b13552d2e5a5816314b52d2e047808d07620edc56e80b51406296a564c1b3037a06c2533c63f0c81283e0b18a5a940f1fcc57087f6837f06cc0df81b0933b23f43b981e28e57131439542c58c8e0b1441bc4911ba9201e2298487106d195e32b84868b4714f455f81a10e1a0eac52f83b7010e0e66281873b16e2044a013c1e3004e08f21c9cb4b133a299a162cac9133a2d2c5038393100e0b141cc85a31c3125fe5a5899d12fd1906564864085ef2d2c4ce8a0705ed166e4ce8b4b0b351a0e5648682891b2b2424640f5933a03d21c7cac9133a2d2c503838e8c7f26745a5863e870f26745a583868b6726742d9466d933a2d2c507436f933a2d2c1b74277933a09da06fc99d01bd131e5a584c689ab2d2c336400b9696002c65d8cd088a71354229448789aa)))) (q (q (ReplayFast.packedGroup 6 0x112a50dcd0b06c1022606489b4804b00dc0128088942f32845bb4a0f92b62c8c4ab495f92ee22e44af4a0585222caa4d8c20d052221fc595499d9b722dea4c9c9f10d0a275a17ec2fd0db925562d284c69297297c14785cb8b96297a49ccddf1be5085e447821692572574580896091f325b4458878316022572371c7910dc523be2638cc890f7131c31645e184f2146e1ec851a890f178424346418c76096c32048499b22368a02bc0570131159652c82bb0ac920f613c8b14906f36e45bd8dde906700344da452193da1482409c48313c120263ac8b248957325c64c815304b212aa28dc2d705a607f428d48079a0e0cb204cc2d7006e02621c3cbeb17fe26841c347f991a21aa45198e871d36192c49547d78406078a1ccc70d07311e0e458866a8ec722c42b347498ee60b3210bc3a5042d1d0625887c68dc722c4371898d160219aa371c98d0acd1b5e51d88b90dad17666f08df30bb220dc70443b3918a28ec1d9465d918e01921d9c5ff076516b63ac896d0cb9074e2d685c503a51b7e0b38b4e8a3f147c1de46d193f61d1235dc75912da27ec46f463f8c7e0c9c32082731b0d1ace4628a3b1422289a32ec5bb11d1196e31d86408c9f1d3450e461790d21292309c4f116d5182e674860b19d500c629980308a4b1b8c12745198ece1fba287c9ff13bd130e25784158afe187a1dbc7630e9100c652f803114ae021c39d43ab8756090a1d9c79114350eae12884f486fb295c32785b70c250de63ac852486232814536429b94ae194c257850e806300c452f417f990605fc52c4297821e1542144c88503be142a105c50301b905fe2d9865a81471d4435940938b8e24aa023c5030e8100c60518a5900620eac1498379008e27b414788490d7624d451d88b9011e0ec41db83b3131a14fc52d8093051a0a4438d88170362071420585bf0b52033426484da82bb03342df85a88147011c1bc8031011e0a4c4f688b907620eac1db83b314b6140c0518503052628ec38686bb051202dc36f40a382ba105414d899101461b7a0aec809126a0a3429f881701261c6c4c840a38e3602da049c9fb0a0614cc15786a10e7a16fc2de80930fb900c64038047117227ec28183790a660ec41da898d01160234047817f14b600c440b81e30ee620f4051857f0afa142436e853f0da20b1a051c3b1008e0de4299808f14b600c440b81630b2e0ed40f180870a061f743898719041500c602389fb0062035406c87448063011c2998379100e296404382970fae0edc1d9808f011602340bf837d0e3606c405181c50e321c4c5648a83117227ec28183b5131a142426187830992186c2858579114a227c04a8071060a241c44b87730fa2154c3f282cd00620c44219815d0611130e0238379100e0a5c284853314b2021c3eb83b70766023c045808d02fe0df438d81b1038a1c6438988b90a060eac1da8a0b13fe1324217850b114a226c04a83051362225c29487e50b7e29fa1bec8b913f6140c29983b1076a0edc4c68ac50fba16fc2bf857d0a121b7429f893512d6259432e84bb120e241428c8b390ee6033421f85a9004d0a5e52c89fb0a060edc1d9898d0b92156c2dd81c71272150c38684c3039e2b7c30b417f808e22e41d883b5076e0ecc4c6838106fe0df40f1823d02fe205c52d417f94b213244fd85030b5216fc05b8543052e1c6c38681b1038a05fc2858509114a227c3fc8578900f296c1d9804706f20ec41da880710261c6c38987191066023c1f98163102e078c105c773117226341058519058e254451a890d085e281a105c8b913f6263450589ff085e281c4aa89370f3a082c4d385b50ae223bc294483d922214e423c48339322296a409c087008e27ec28185330fba15fc2be8744900f0eac1db80870a060de429981a10e1a2b142df83988faf22c44fd850311b61c3449a87dd0a7e142204ac8a311361212049c09501251e0e4a986090c06269c4f047398926178440346d192d6259425d42ed9bfe0bb4700468f92da1e444b1465d9036285a32dc4c70ade0e4a2d1c0d511b1024e04981128b1f37fc700883f14461372290c75909d50de6043804713da14cc2818378898729642dd85c90a4218640e281cf098606c22adc0d301ae16ec4c9453f8eae18ca273c7510eda17ea26fca590cba28fa0f7c1ef140d130e38d869e89571974332824e883b2ba42bc4379911e0ba6458896d0eb21d1c46f86ef0d2e1cca160cce919e5086e2848550808f011c52f42178f0612c429f420b929625444eb41f9911e140c21184b1038e2d445a98753140e078442041bb91361fc20c0c1bb0d3e05fe0e7887a808f0ec41da898d0a66021c4f8850302fe0a4c410881f043623140238951146a26f44e5818103f223145bf41f983f216fc05a89b50d46078c3b982c7140e087c0ec41f9833e272c4de8953146228d44a888c5103e2084149850313e2023c29983b107560ed41db898d0582269c12b899d136a29640f1877303f20b1c47e8a070fae085c0bd820b0d421a8c36880230e26087c12282e914d906060bf821b008e272c4de8a31146a254446282930a0627c42d1808b0a660ec41da83b7076626340c0841d0b7e02d44da86a10d46078c38d87130ee60b1c0d88a0706f2085c10f81c514da163c1098714883b06040bf821b008e272c4de895312a2231440f88210526) (q (ReplayFast.packedGroup 6 0x335452d8a9506fe1f0a3e7ce8f12263a4233dc29910fd144605580cf0a21056e0ad8a5e83a7232433d81d28e571e4c297872a8ec3021c52f4673815602ec4ca43898ce60e2217ac2f5071119d6339867488a70bd433a438588a60e121b5c45306d51a0e5ba86828e732dd46f2472f96ea378a192c32516f102060408b7886c334341b0472199462dda36fc44d14b506ee39881ba8b832b342e045218a4229721d9c98d0765139e45a84e68147206405146058c0a2b4a272c0a709c919b606b89a885b30b842238279063a01a410682d88c37070430d465d8176033c49d461382ca26aa2fec32f01d20f24461433f867e1b7a023c04714b90bc654b8a5e821f043c17841e783ce2bda2ecc333104d12b63c984ac81630d1405845af903e20ba13dc27b0bf9169e2ec884e877b03241de8a0285df0bbc2d74381899e0e022cdc2c3165a256a2b8c66d0b5d150e5348e0d0ff114e6679862e8a27335459944c78246187a196c59b0659112e3b88612885f1f043d3845e883b173c2b843958a1210742854381965a193c1214369898e175a177ccbf0cd90b365668ad6843b192c2d3873883f313c40fc42098a2612020fcc771120507662e78a7882f30bbc1ca416d95522dda08dcdbb16f5022651f816d085e29641fc817914b626341668a5f1586295c04383f913e226340478533060202240b288171006082436988d306d2275c08d8a35017a08740ec4089911e039c04385030e8e1e440e089f113c61c6c0fc873316fa000441787610112201412742cd94be021c52c81c114ae039c223808f0a660b340af8817052208241c08a8e859b1e44447850313e2278c38d842303f212a43408b7d170220bc13c8773059910be0b6817914b6297c043842f02be05844c6858708961e443fa831d1586023c29989b5060214e2225ca5b085e057c0b68a5f011e26d4148820907022a3a217c16d02f2296c52b898d085e03ac3c8896d08bd10be52f80870116161c4f88223088e2634046808f0a6619744528ac3063a0c043c887f5110a1ffc3b98539047a032440280bd089610bc1d28a350a8519762c384470cba095c064896d1172011c2058279059a16fc1b98a028cbb023c22389b5052208241c082d68a4b07ec5c081c70a49150e39185e68a731ffc3c889f1044600043698acd11a61c840fc89d7100a1c4c51a80bd0bce0e92277c447041a0c7427789b0859b223c28189f1059a0b5c0388ac710821d341218acd14e913be11a8a0488970ffc45c866b13262cb2044c0e70111093652c8c8510860c9a012c02505ad088e51889710e320d420f0c5090ad6154a08dca5701ce1e44447850311a627c4043808d011e14cc390874703f2281c402871b12da1d641c082b9017a102c3e781e10b7e12dc12781130236096412682230d8910be1c082d708960b421c0c047158e02f21bfc4c7000a29040a9419d917219aa0bcc16d14ae26341ba838106fe296c52f84ef010e23140bc80eb0acd05e63c8843b02c627c4217819d02f2070429989e30e3607e20bcc28f02c606744f885030f2214cc4da81f903c61c6c18089e3059a0714038862502f113be21d828f08ca21cc49082a7008d10be2d486270b7e25b43ac88b111bd0ef62df88e485d30c5c535420181ca2d3a0b6c16d010e297a0ddc9ff0e462b7c21781bb090505e652c858702f105b6299816c82fb0ef444e86a482f3296432e84c90ac905b64628503111e297c52b898d16de296c0b6816502c605840af89f113b227fc505844d0f2205e453d8561095205f4277865d03b2090c50388ed0a7105e652b8b6f111e2454100416d94ae297c0b686850d022cb40ce865d01d61cac566416d94b6263452b8a5f16de0ba40b689f113b227fc51a888f0f22150c53d856109521cbc226831d02f11cbe32e81d90486281c47685388a87297c4c68a5716de1e444478915040113be13c831d103a0c144da82a309dd14e64b687590b6a23a20becaff02e626dc3dd817c82f3140c4478521017a09e4563817905ae150c3b985b50dca090a100c9f10a06223c29080bd0dba09e42d6824f11ae28540f0820114fa281a277c20305ad05b628189c1139e072c21f828f146a28c439789f1111e2454046808f14e22bfc0fd84a50e9a1e441278a7b02da05cc27784a90f76090c0bec17d12b9072e4f88539120a072c0ea85428e5f25b45b142e994ae26345b785e301d627c455b819d087e0a3c4c682e90e5e1b0c360833d13691cbe4f889e1111e24542818aff03f62d4438c87130f221cbc57787bb16112ade0ce89d685d3178c44789150a061b444b687590f0627ec05e816d11be1e5c3cc82e9156e2daa5b7c46d08ca178c07589f113ae05940ce4b6b82fa090a5b1c503111e1d644fd80bd11ce242c22787dd0aa61c4c25885e70da12d2e4b68b1896731d9c0f7890696571c6c29d457b99d215ec6754b23921e1d9c4834b098976120c44585529603025428546df81ca1b7a374c6e90a5126b606d80d501b226b254accd519e61f0c54a8a36833333a46758a37033206542ea4aed87163a1a574c08b14bd09d6405827495bb0aec553c76d13452a5641a84c6922f245c47b4a858a12120214bc2970a9929fe3b982ce9427284c5bd4a779b46267251fca3b131a22e43c8866a944f09e404b82d683df083c0f74a2385ce0aec2f1444b80e2) (ReplayFast.packedGroup 6 0x116c21b496989ee1f7223fc8a308fd1f3652c83eb12d11f263e487cc89e71dcc3b88a8e886f0c7c152442b885610da172c4f30a0e0b924bfc0e9118505fe1af817e872725fc1c98a5684d72294135840e864b2e1c27442cb864a325c04082cb18e231bc5568c98826304c452c40fb81f62962196c36f06592b0e11c8b9086df0dbc5bb4a9586de2e122abc0d30aad16b64fd85ac8e8719fc3a145b1819e16c2225c0a708951e66053879886fb0df452b48b596fa29622cec8b50b39287611c8b5893d722d450e495f87f22c6a2f9c5310be5216e1148ac28d670f3c54a45018a0229721c2c38514b919ee1e7895e8c9f2064327434990361aca0b3c34902ce280a2cbc9dd163e275a14ac2950b2d019640f8064844727ac1114347868e19ea175c2eb1bfd05b642d816c944f058c56442e985d2289a5cdc0150026054a5ccc01b002e054a5a4c7b51b0d2ade0e281869277160449d472d93021cb223ac5510e3611d238ac98d0d1d053638a814d0d4523064c68ab68dcb0f6454742cf91820b3c37248138942204a586cacd0ef613dc2af87dc92ab25d42fb845e809f22e44aa401f80ea007c0274ac5916627bc3774ac19692025a0aec8e502ba2412549c5c90a1111361728a5b00e20704226818680a3014456048c98b7a2b3438b8ac482ff05fc464406780ce2a4a57ac13300422c32238c96f08e107960f28af4972f081c24b47439476236a049ce971d9e024a34cc5e90e851a5e34c86970fb916c652b82f912ea16c2571cae30d45138640084e096d327bc0b78b79074a2da2183c30d060e04fa5cac7b3074a1ebc00842eb9c0220fc1754b938a12093c2868576972311a44f9863096df19fc4f789dc96db03fc23489f311852d8e208808d011e26d42f486cc8b6316c44c14b27932e2db23efc3a50f221d043bf47c995b61f223ccc79905861f7a225c98d08952aae1a88b6e826304c4099803d16c5008609980210255256e593895a825b2aac0964a79916229e22a7c70d0a9e154425884fd0db92c26584816c971f16f44f781fe95030acc2828a80971b19fc2de870b02dd2e2e2de89ef11c920ae2ff882a855b187c2aa854f0a0a225c1564b898116297a4aac96d0a2d23266418a5914ae31bc2f58954892f23244c7849686fb1c5c1be4a1d8e9e2872168c7730ee20b425c3c46114bd19264cd88fe8b3319242cc4b8596ee201a5c1c7730d992e067058a6282b319fc0ac4041808204c25bfc5bd0d292dee55d88e712ee2dea5bec139017e04ca167c7730ed60b3a1e5c5bf07952dee2df85bd0231214e52c80e907e6214a5bcc7350f96093a593cb2712b1165e1a58596836b1c6c0da854c8b73296407385b89613198452c8c85191a2c22150c0cd030d0a7614e82a096b31e545ac4b7786be19846468a170a252dd625a897d0c4513fe44784fe91e339e44784b738416269a5b7c8f70a9d2a2e4008a8a93631dcc513455781aa12c42ab457199aa15c2430c89f0a1a218242ecd87136116763b686e482a7325c64c815314ae17ac52c885d0b3928a6283857693b70b4c45287ec90a704f401e81308173295c1ec86cb01710f4e1e9885293131e444bb83c915dd1a8e4f786a2924f1ffc4c487f28b970f3c493445d88ba08e452f445d88ba28ec4ed853d0b961cea4a5c88f096a152a04cc31d007a0104148809886b3296c06583588be71c9c2f9438185160e0222ec94b0a621cea191c323087211722e5ca290b951f5e14687d68a5325bc458852896d71234343494b94be11844a54b63817e0912549c237152516e609f81328a5316e448885288a4f22d42934a6f911e29ba5a7c751148511c636e88e50a7e11c2597c5df11c92ca6222832893b719fc4f889da85fb15cc0a882fc9637111c106802a8d1b03fc34640fb81f608f402084048d1b11a41df459d828e0912033c0671525150e4b788b911bd0e7e1d0839f14d511ee6c7859d1b521cbc33b8df70d061a342a144438886073423d426f848a09bc01e826c8207059c05740fb820603ea584c85b160724fc50b4aff894e187a21bc43714d50bf6485890d05f92bde21b832895a727ec3734ac7887a00aa561c3cf0655216e2e98a1710b61c822d5c5c50b5503ee07d823c8b970a4c2e547fd90021ff255bc791155325b44588b7280cb232c03249db93b62ca44eb4a9799e60d8254ac977116224aa417ca09105d29f64b68791125521fe258857f0a9d14de29b887e94f324442d64a4193a227344ab4a3f96362cba4b0cdbd0d0506764e6819c871f1e440ce42c5871e0b123e0c7c112c128a62348a5e8faf08d43eb49b7901620d44ca49b19b36173432d4113957e044a26ec0d109b9116644784a908b119ee11a867a870b223c581435b870a0d6a3c9c78f0f261b9a24fc89f093d26ae3b8889f134526a666a832c932b0e9420c46178ee6211c16b45018a02185a4c5c3a50de212fc1d749798a121f724b8c9791216239a49dc7090aa1244e5298da689ff13fc43488408dcf090c37385b511bd149e3a88a1c871b2844293436b86d60e321bfc0ef0d410b061bf82c091db12a4121487f911e12a451440a39176028a427c0df0b4920be6d3880f9b7a1cba178c30b05e10a6614c89b48c77039c4c5411b933a046c407863b146e017a413cd870f851fe66fc8e0c82af325c0ab8c988f87170c2e6899c86ff))) (q (ReplayFast.packedGroup 6 0x1b242df814d1479029e51d88b90b5207c451d88b90b5202b4053806f13da269c27c844d13c107c60f8806e83cb023404789b504660a440f241f189e21fb42888abc80df001400d801514ba09e418581f115f6164428289fd0e1a071c28487dc80b71b6c52b8a3b0d8a292c02d8245005a0454359867b0f361c0403782c28b53296c03481870dbe10fc5b7406f8db6296c52b8a3b0d8a292c02d8245005a045433d86ff0c0e04d4265814900de1b840c3450b8f22262a228c0cd14be28ec45c898d14b6032c0628479135a244422886ff0e2911464da80010116142451d853d0a1623642ba84c50a0e11441618ad48213031c09981090b5117ce562857d0bb912b64c6840f097e296c0d681ab034a1e5420887f7018a1b243fd86db0b7e1c344d789ef0959178625f8b8c85f71da459d8b3f05f500f601e813d026d017602d805d0231056651d88b102b2209441188c082b328440ac45dd8e1a1b52107c20f0f9117564b189770c610d8e1b18a568abf042c3fb44df81b203543a244db94ae12d42f744ad8cfe1a9a24ac1410cd2295a237c4cb019a18f451743cb91a60eb45ad43518df61bf42f143038f2a23e217fc8e715e2238a16ac5bd0c450ab665f89a88557132c2b941f3931e2c4a0c8c4f11635051602889b48067297c0478033011a263451d85e9071d04862bf84b10559044e18e85e080eb2bd436d401d80ea007411e403b967a175451b40398c0e263c4ab403394760ecc52f89990066021c04683510f2a14f452b80390b7e02d435c871d0e1a19fc1118aef028a259c3ee86a113ce23da01cc1ad14ae26244c681ab06a2297c04680390066021c17f853d0342008c08c803b14ae1e5412b8b67019a014c08987270c0a132409089a709b6137c2ee89a50df6199428287dd0afa2652089ca5915b100ee35c86e280731e544a3403394be0d4404687950356251c52f80870e1a06b429e81a100662a442818a5716e22624089403394be2664043870d06a20c0c33f82ff06021e540d681ab0a7a06843d987dd0b02160c15583cb082200cc30284ad14b2295c1008a5a80671c343ee867f14ba1b640f9825708de0b8401d80330072197412184770ef60b540c8855f0ee6268c52c446f87661eba1e5caef118a088c4b388128557297c043853d0e1a1ecc3ee835105fe0c0c33f8a5d0db207cc4cc8795035a06ac0d0879908de0aac12b82e10cba1ebc25a85f3095a2964121877b14b612542af86c907960eba4a3c239103a2c6c1d9860714ae296456c47b386a2297c17f83030cfe297436c81f3035a06ac0d0850509ee23d43cc82ab05c2095c32e8243095a1ebe52b8989016a13645b3465d91961db432e479994be0d4404686b90dc51c760468795136a1ae400089468dab13f43ee439992fa16f44c140b381661b521a8c67f16c22ec438e879114be0e6452e81ab0a7a09e41a887990c0e1bec2ff8a5914ae2ecc4da86cd0ee626344cc8a070ff61ffc462822309ee1f7447b85090976246c1634799918a2d845d8871d06a2297c1cc8a5d04f21e4451d81ad035614f43d7879114761e6452b840712ea2a323d7c9b50d9a1dcc4c68963140e1ecc3d7870d09ee15323cccbb316ce2964066872716f91c76307872a86a32d845d8879914be0234047879114760e6452e81ad035614f41a88a5f03561c742ff82c314ae00044da820114b51c765b08bb114be0e6452e81ad035614f45ca89b5080e080452d435194b21c9c30385f30e3a13245ca8a5706a22e125cac79914be09e43c88a3b00021b341218773131a281c4b1870d03a62e525d9c20114b52ec60438a5e975f108413e8bae975b0f1c1f983be96c3297c1cc8b610e8629640d681ab15b2101e20385bf17592d865b08a5c975f10fc20b4b61957e26d256cc20114b515660fa8558957f07b43eb462f863a056a0f9ca5d04f207ca289c3c700620efa1b1c4b506c50e665b081ad0a7a068456c8abf147626241cc432d872632fc316835f02da144c317832d0c1628dc002815295b32d8452b870f0a7a140c56c4bad8d92296a5d5c31d06092ea625487c4953f231454f4b7d89922df25d3c5030a752d766428a5917d626845ae4189830606222d0cc99192e33a4675860b0dee16825d2cb0b0f8d06260c486a6974729444ce48c78c16231a5d0c44713ed11ee52e8dd7092211ea597ca590d96123a591c06d06b129be3c88a6e95d70a0c3604a91810e024439d4a879296021c52f494b8e761c5c2818aeb129527e64598a908827295c25a8412918f28dc52d8003167a0912191c1c307de0c8a327c8c70c9d123e52c8133150e04d21eac3d512ee123c52b44d191722e82175c98d1645027e268800305d5026e4f885030d490186030809b013e29aa4bdca570b7a25bc5bb82f9165d0abe27e82ae86a303345be42af855e147c4fc897b06a12e864f78596973f08c43464b9d92fa2dfa5c8c3df07e229aa5c6c801075d2e1611e85e916cd2df652c899709b52046400881096ef16f44b781fe96b307140c74b1f931a0e322efcb8d0b7a177c5c5445d88ba216c52b48a789fa229a58dc8c5131a255a582c0ab014e251e462898d128d27565088a9f160a2752556ca6309223822467c7c909fa0e92051c79b01451e6646782e7098a1e62502c44714090fb652c84c913360fb24ccc99908fd1576410855c88b7) (q (ReplayFast.packedGroup 6 0x19b2206c55f0fd9043e258810f0a95101e4218a5887eb2e1c51c428b851613fa1bdcb870682105a03bc1cd00ed0dde1fa82a486eb1d740f68b5e86a32d7c5964303874a0ebc4cd84c10de10b5e1188461077d0a363d287b10fe109be4528b1484db08a407f8bac845708fc13d4213902e032411e41e79212154a0d7c5810e262e9a0d6c5b50e0906961b5846b06b5005e4c0896712c5004e00b801314ba0c2c4d2417f81b626ba096c7170b1104ae096812a82db29740bf803080ff01fc38b8c7080ff05b406f8bff06be2fac03f8a5e82ff1d74275414d94b2320c2f581d0828b26cc50d413594b2039c0a6410992da1d3c26640518f2e27aa012c86910c100363a181af034a056452c800d14be021c0848033004a22c40d681ab0a7a014452d8279087e079c20b405194ae17fc09a400d93de29640128a5f14763b3c64282cb010e2fac1af8b09199a022c5ff8b5d19921744005867102b206bc0848ab31b0e19d4019800d1162023470a8e791bd606b40d5853d19aa2ccc1b08a09028a18bc3ca8239103a3a8c415840718e2210c02841458066297c4b680870a7a047648a85f28213010c3f08a5d035e00cc01289ed14b2297c4588087008614f44b68759101214fc4b8890d00421bec37e87110e12258c4ad822b08ba29b410987c8818305fc316407787fa2bda039c14d14b1019e1018077151d00964c688d30066010c45281af0a7a297c043802506a20c0c4b6815b10fe17ca012c3b1004a023452f4025804a01cc060802503fa28ec469804d00cd03064da8a5e80cf06b40d581a50e86019a03ac4a903c1019e2d4807480bb1d5431940259476009436f88d3081a2dba012c0250116297a012ca5f0e1a010c4528159035a06ac0d2802500ba25944b588d3001a010c0d281590a7a1fa43f187e708fe226c01c85810e3e15e4038814480bb00cc4f6808711a614f429f8020804b297413c82d705ba1d0c52d803714b201d4098804d023a02fc012801d04d900e624284d68043223c3ac870310fe1ddc127400d94760034459874300861f9c3f08a5f136a29f452c83f9035a06ac0d281af047227cc56185d50bfe042452b400d8086229452f8159051a0004047808d041a09bc469806706ea0dec1bb800d006e0b5c03880210fc200e2010c043035a06ac0d2853d004203041ec898d0fc201745828a5d149a1142137ca5f008622940d7823502b20a341828897035a06ac0d287d7089a1d0c1378b5488a315b4121426f87f21d7410688a5006e01e4060826f0fb20ae2226c74314b10f5e0db845507ae0a1a207c6770cf229446d342d386be1692160c3a50e8221da155c755121e0bfa119c2c1100d01f6545880109622e9203cc07900fa0b5a0e8cc8d142d02ce19a80b2837b058c31d417582d205d42404185830a074424c41919422206c4f04187837a070c53541838992228c4cf840e82f712d454e40458b86011208dcd9b0b9a29da022cba3023500d601a804505a5030652c801b018201d20a1c2790dc9010e021808b14bd00b652b813d005a145202eca3b0e021a4c34881908087297c29e8033010e25b44598043162228ec34786ff0be6034402e41098212296202ec0d30b45014e02e80530db5042e28485dc80b708e4317405192da26845f584e31cca32fc4d4847b101214fc4478a790a12153a021c7910086050c47586df121e24443a18a3b00b606b40d2853d00a2042c0458a5e8217243c4888a3b11a606ac0d2853d0a12042c026817b02b214f437f818282f725b44b1410b830e113403884cb0aea28bc0bd40518fda1fdc265810b0dba297c045850904660134028812b00e20ec40bd85748467022c469853d136a000455487150a0e1bfc2ba41838aea297c038883282f71bfc50740438286243c488874314b2016c0d681ab034a14f44c681830f2205ec1ba837b0256132c3f680430a1208ca0bdc05b0e86050c4c688ff019a1e4436b8a57121e244451d81a50a7a05ec0458a5e82f714240bd423386ea0dec09584cb0899060e51d805b11a610345b7417b91a625b43c1896307622ae437f82aa8287297c51d805b0286263423c89f3071d050e3a18a3b00b600cc0d681ab034a14f4119898d08a2297c04589ef12da033446988e511ce060c0bd87550e9e142422684cb02560ec42cd85e312560d4437f860d028615d2228c08714bd11362b9857700e22ada119c05b11a6103451d86df16dd0516006814480b7016c3a18a5883cb24442e4847880b7016c52f413593de295c4b78b770e16177a02dc05b006604d452b896d14b6079401988b112da021c29e89ed111e14fc41485090bd9079652e89ef0ab606bc0ac8a3b006622c404381ad034a14f433f84df03ca14241198279063a000c48a851b0c5e053411c8997060508ce2ee81f191621b7412787551649079e4fe843f12da1d0c26f855b029a142408985dd143d079636f843f13b9053605f8139091d04d6043805b006606bc29e84b50e1e17fc4b78a3b143a18bc008887f1589016e02d83b2814f13dc4bd405b931a114452b80330a7a06ac52f808b117228ec0d681a514b616a409a81a5035614f452f808b010e28ec45c84510b5206b40d0805b03ca095c33f80a6826b25b43c884890e2a0e3c20788110dfe1c042658135095a1b140a689b50002079c4608a5d13da158444788be829b) (ReplayFast.packedGroup 6 0x1812319cb0306bd18b656881528b87361c41385c30a4d169e2d38a628c4f29746eb8491168518861f583410c1d106633683a50dde263449b8418885b10b420b461d957607fc5bc460f81d216a21b6c36d05d1011602f80448bc71bcc2db869e86630cc42f1460d94222b5a0d6c6dd116e06b22c1c75511d10bc611882f08b032b8402144a18b061604250460b86d215b202dc05b14bd130606984c08c0b28ec268410b81b2042a18dc0d301ae1bba082ccd5020906e63b8898d120e06e418d4471898a24fc4774361916211c20c4c1890e6a093a188c8ef06c1089611283108bff337401d432b84720caa2f1c283084221ca2d1c99d0a4d0dfe3ac8ad286c3335466e85e306c10abe48982ae80772c3c01d856c83df363c2d1410591de07ba071c10501c500be52b837f005e1f72095c0cb07f204aa2f6c2390d31168e28885a285e3297c13c82f08bc732fc43d45df925a1bc21b1ca570b7a0d8a2eec4251721174e2dd8aba81c7038c2aa45898f4e1f022a7c0d301ae130606d844c88771e3c2e942c385860c966418a5917fe2fac4d085b30b110bfe2e6865a855f203c4a4854e83df33742b641e58eda10320eec70d12d1076e19b84c0820709f419240cf8d7217f2055c0ff1185021602f803b05dd020e0ed8a5f015614f4042834d066e25b404185f2810b296c3cd80850bba0fd452e408592da1e6c52d874f0eda232c2fd89bb015614f40ed8a5f010a237c2df85f30206020a055c79b01562e1c52d808502c6264438d800114be26d41a680af0b7e263406280ff0e9e076c465876d16ce27bc34a88e1126e07bc2fd89d316f102ae52b8001170e021452f8a5b136a0d340b180af0b7e1d3c465876d015602ec06785dd0bf629744dd8baf12fa248a0edc98d03b5020e000808283b71e6c3b68801140d060e1ec891c82d727bc0b786a7101a093a042c00114be060c042816b1369021652c899b11961db45c38487139a005c4dd81db03ba271c4e982930c3a297450384e90ef219b45ce87fb074a295c28482af09fa03cc48686f50d46021417f85bf12ee07920c1c43b030507962998474830729643b6899b03ca232c243878f030627344e389d3140e28ac1d2890d055f227415745dd802e139a2ebc9a10999175635286a10e7a1f72015c3eb0055174e3a786b48b63223c290458997fe18842c445a9879e0b5a2d3cdeb0b4d16964b084d50a3505361af814d18e10b0e64182c28b47203c2a784d594a2368a219ca5d0a0627c425884a90a49065e25484d4831b01a421981970319167604b8a8e8b3712bc211459984720fcc34643f582c60fd22c4c8ef0ade13122bac463066e0efa1b1ca5712fa0d8a1afc35f142e1c8455782d28ae71ed4503412b825629622b6ccbf09ea335443d456797fe26842d941fd8882275200ac31d002a07f40a144a18942120c4ee455f90f624fc2664139827a04e4089455789ca26ca209c717082509ae264826a89ab1e7c52e40df81be285c3908aaf109d0b0e1618c8d0e420534638884e85eb0bd452e4407898a23bc63885eb080e31ba17ac75913f628fc023414589aa0512037c4d709ca19c44d982f48033006403740f5858603d22a7cdbf0e5d149e6df87388a3736fc34145159b7a1ce2207ca53081d14465298da889f32824207436199ea0d8227accf5100d0b2e1658cca89d70b2c666400b8596002a040c081199513960408ccc89af020400543938726175a266c3930c5913161c98cc886bf0d7c2e943ed86be198206fc0df0ba50dbe06b83ec855b0dbc15642139492084a260c229175911e61b789a881c310fc0704321919a0c821bcc37914b90f56458871481cb0f1c1ea40c781ca031a1ebc79508f102760e28071013a15e2189c31307ad12b63cb864e889702a4225426b931a09aa244c0ad0b61121e3c7859c88ff2064293417f81a605fa23dc08714bd0fb643885b70c450f862368a5e828b19c40a242f594360bd20a2c14505e90f2e4cb856684431e7411042c381be1982110c4c509c9074e1a0897e8077182c5cd8a550075038636f8b16802f03844e889cd002e269c3078714802f20844e689d301c214f440f82c314b610fc0e9847f08f6274452f8b1d002e021c52f40178a06223c11184650e1a2b543a18557127617b43c886cf0e662dc43948a5901ce07c42c18509002e026c536800504421be45a6818b175e01a41e586c506fd082e44b853a81c30fb40708a5f08ca11ec4e9820b0e360f8431d8a5a87db038452f847b13a6208440f848714b6058c0798a590576082c38d89e3038a0fb2243ca5913a22734410881f0f222912070c0e114b509464c68782818f031c31341b5911e12a40da40e1934e11ec4e389d113a62c74410881f01c2297c2b5858704a103860b189a714be119423d89d1139a208440f856b09e2291452c863b0a06263452080e1111e06d222cc5031441094604380f302c609442328a59038218ec38d808d013613b428186a10b7e02bc208898d08b2296424388c288b3116419584f10fba2ce439e4459879e25dc3ac8458890f04343e6447f95ce269c410881f04a213d223dca5715ce208440f89a704a213d452b4479931a0ed422f43218b9e0c82235c96d0d2911760668b66854b0fc415240f781ee2e1222ac599090d1146586824286f327ec1bc444d93de22cc562824f1616))))) (q (q (q (ReplayFast.packedGroup 6 0xc34374859908c20c6400680ff037e0f1421581c9082e106c195460194ae0be41ca44138826295a1b1c46514ae25d425a871709120d8c2de88b913de1804299808d011e29c45c58923171e11cc27b89788cd71e44577463991621e444c6866a8733093c27e8422868f095c5af89b50eba0d1a063c5d9018e26d21cac39914ad07ce45886390c6e07cc1ca46fd896a22bc08484f705f119163228aac8d1312443fc451789221a22020c51712b22964075813900811bc62718e79168a3a6c3448a6514d20e2c37846fb94ba005c00d46f9911e22ec45e8243165a2ea2195c23906320f3419546f393422ffc5f58cc70a6e0b0a378c21d1cda1b92374c34b069a26d2372ce7909c62192371c89910b2121451546e1848613c41db46db92ea046a36cc50912361b622afcbeb17fe159c2af41cd87e2073236cc9170a111b5e52e81ad057a1b12367c57f09c117c62f889b489c312fc270468d896a1e1233dc3e10cf506260c4868c8d8b0c2c41e45938e8e093a136c139091d062e231818a81bf037c6638beb19ba2c3c27a864f0b25062e19b826c801f062c007832083170c74552818a8d6f0204197468d9b1e1f546d188d1133a24e434646b5864e19121c0c5870701143e4f2850e8ccb12b433246b197d61ac22b7cc8314b22fac63882d30add0c9e5f58bff064d1a363448a6514d21a322b3cbeb0acd1a4e41f86928d67023404783208adf21ec2b785d68d632ffc4d080c08cc319846ef46ad8a662e4a12dcdeb1b36191c12d82c48d2b39b433384e31d2d1a36736868c8d270bb40a946919cda10cc345830706d6261c1574321954a084a104c8c5064228440dc82090a5a07e22ebcbeb0bad024e74d80928033297c13c8018864f2684193468f90f615bc266447b9cde10cc271838b08f511365328e6d08661a2c347844c824b04942aa468f9d36138a2efce790bbd1a36219835b87160d6a32ecd9b0cb904a60948a588d17106427145938b261332341c57d0fb9192e1688e970c95082626488c5132e0c845088771113e07e43f78209167e1422320ca65170220fc32086428cf7385424d414d87da0532275c4eb136519c674d8e6d1d06024a332c2bb0bc9024e20c80928cb311a42fe42e788ee161c17344459bd612442224043913e010a32bca430ea225ea326cd9b1b0e2cc403c85f286b305941ac464b8b8e0abc0d2463388d211b455a4009941a0022316ca651d3639b41688e8306d63a5c2e382ae8be7363c28a80690935150e3ae81f50b7a27bc2a145df95da135a222c68708890ff64c7872483930ff40e445d38bee2d2a194c18d161d07260e4832884b720fc12d41d183a20d7a2d8cea30c95160e74d85c68b031dcc442455993e2231456681908a8b0f7c346444594d211121adc30706b5074649f81d08a6f037c49f80e089af1abc23d444d860e1132222c7d508891316157836a878f39b41e344c19b36173433e44458d5223441838b4506b70d6c74d844489671f5424dca6911a21aa45a2847b860e3a6c226c36b088b192c157425f9c12097a1c5c38b0d5910ce1c58e88883328cc35643c794663a221d9cdf91c1d0e4e6fb868a86df37dc707432f89ae19c2183cecf0c990b467678658855f3b3c32b412f825e2962152c8150cc90a5e51682d084832b6c21941dd81b60dba0e6c445039906b62ac8a5c8343022c52f412b8256296200dc5b114b9005600d8014831b05dc1c94189855e19b20bbc35f0989047619783eb078d046e4c689428217103459c824e81eb0f2435c897e81c303d450b40b78dba160c12740af8eee247a03ccd870235010e4088764806b200401a403383121ada016ca5709661e22002c005010e297a002c033000a14f452e85030e1a14dc44787dd0b620de414b89a702ee06b200cc02d14bd00161d986e3006627bc52f846914ae296c24d81c104f214f400c88d301fe042c0d081ab0086229415280050dc60ee400c400584de2cdc48a811d089a1b74585800516f61b140c68306805b08c401640538b6a23b201ac6dd0ba60e9200cc3b3003100b6185826f008500663718a570a7a03fc52f867f13de02bc3b083cf173e28ec52d81c101c206840d58043005a014c452801905260a3c4fc401994b600d4122801900f200c2057ca5f14ae296c006847b116627bc371853d0066042c26080af126e0aac08e85090f4207743c940af8066042c26085810e1a266445989ef0cfe1b8c29e862d0bbe1064452889b112a056c120823f102e104405780b70b7e151455d86a7121e2da40eb8484883301f41608b0b0831177e2f0810b0be613042ef462d8dc611a452f445b94ba07b436682b705690f1e1e38b9e859716fc0b341cd839a116a005c00b0ce232fc16544cb9b0e366c2e6882e8237363c08d44058996132420242f185e2297a2ffc7b9122911c61f68c8d0c6616cc23885fe854b1114152453193f614fc36e86e88a4f121c12144d5909a2954316418b841a2812085c53101ae042a034cdeb09a900d603480350315135635884d51bed14566f5868b0d0e37dc2488dd503dd135628a84d50a4d0bf604a82fc8cf333a4675864f0dee265233bc3a51682093a336cd9b122618f2334c06905c228b2198c46506610b4616889da8ccb0ebc3f988a514fd19866c88da3142519762e68a668c9f33ac0bf8ce88c7b173440746058cfe) (q (ReplayFast.packedGroup 6 0x2fac1f68843038218ec29b85330e3632fc27282510de605144d987c90cfa286c3ae87550eb21d3c59885d51bae258427e84f7101e1a1c12787df0faa29a400184b1097e1b3c44b88d1028224741ec83af0f9e02fc137841900ee015a167ca590b0e0f2c264860301aa1c6c0d88533038a0c942be82e502a2027412188a5059d0c9626489970f2225b43ef83a50a9222b4503809d0e9109061b181b4843b0aec3d187bb08bd04ce147843f0756023c0468a7081ab00344e680d509fa15f429987dc81ab265c2c3879112da0e943e48a4f0e9e14cc228407785760f2a02bcdd712da26845ff8deb17d63214099856707ae182c17c807918e22c1c2b88e6d10ba10cc3218647043900f64b6803d01ce03ac52c8791163100f667f8d8717d60fb452d800d08ce297c0458bff134206d400a843f051e19a40a980e109ca0cbc22984911cca37ac70a8a3504463a8c4e089c9139e27344dc807701aa003423389c114b6297c0da8077002a10fc147866902a60c74248896d1cca022c6f58e151d4627244dc8cff038218ec299808f011a1c6c65f8cd5048210fc06586c7041a0fe4563803d00ad090602e8021118e375c3c881310ba631c206acc83064a159c2e88a1b09f233540828d8f0a2216943438a69079a1c5c638853305de170c41387d511a203543788df31bbe375c4478240879b25b40da83cd18e212d45c785bd0bee0b5428488710caa194427e858b0a961bd449e43cd9c2a39946f584910d0e29a452f8015087e0a3c334815312da26845ff8cff1b0e2fac17785c3104e1f5446880d50de201746f988c71bc232fc1934241922a090206accff002a10fc147866902a612447328deb1b0e248417180bd1bae2c1c73684330d1608743238643079a25b46748ceb118e1bdc06a8791041d0f3665f83268263361c5f583ed17fe268407084e5065e114c4d98a1b09f21bcc59a85d70c16363c28885a500be07bc41383cc80ef2b2418e843f051e19a400a8a59038218ec03b8139036e04c4247898d07f20f9406689b111fd11ce52b8abb12fa11ca008c0110e6e093a10ece6d0cce1a5410e44d994ae2e743a78600895b29741c28503111e1d4c2c940538e6e093c36e8755110219cc02988e887fb13f4341420f8dd6093c3aa820e873312d438b817b07310f4e02f85a105dd0ca66eb81ee85e70ff452c4255861a06dc1e942419162140c4fd8809017a1b4443e8aa0847f1c5c2de85f70ca62dd20f9c60b0bd61684638832880f722c44b682ab0a6607cc3c88b4a801b297c006807b0cfe236a03dc00d14b20564002400d8482104c120800d1336296c23284c9093e0a3c21f84ad01a6153c4c4804101e6020c19b8103082e1e4452e89fd1156161c281888f002e17045668525094a05b412a852d0ef61c6c2ba8071011e08fc35c8301052e03dc05a807b05e61362256c791001a090452d804101160a3c232843f036a13a4459808301e613244cd83d512da180c15d82ab0ad613dc28487dd0e36278c0e2809d0af20a9428383a4893313244cd83030cee0e9444d84b100fa15fc27082a50a66225432f866300e2025424184b90c56126221ec7dd0a5e1bfa1bdcae30c390a7644f84c9164e1e0406c86ac82cf0a3c232843d09d20dec4fe80f309920e944cb87f30fea1dcc14e8305082225b40b385bf116623cc47244298a3a090a20dc41b08520dea120c46514b2296c256804113221c6c299854f07ea0902256ca5b14b2119402083ab07ea003452c84650082296c4c885330756020c141808f011a13b421689ef116607321dac8c50371090652e8503111e005c120854c85b711941988a5d0a06223c00b894b14ae18ec38d8241084509463fd83a50a121b520f8c771131a281a0e6c71b14b207043c8896d131a0aac28487dd09fa13dc46781f10582262c128875d0006225c0db891d04de073416d83d9076a02fc2dc43ab94ba140c447801713e2252c0fd8a570a122cac31d436989621b3a10ece9d0439094652b8489075507262da84fd0d4506d652e85030df505e665f8368815f37ac248817880831e44128400d801a010452b894b0391010652f80af008207244f8801714b6223c2818465036a0f2407982390aea2b24191816c836b11dc2328503095a19942ac8a590a5e06d431d40af8082072400b847701131d6445c896d06a202ba020c1c914b6005c21f888f0a061484544827d05c628b4036894b116613fc081896d14be11943608a7106aa02243c8804089ff005c443888f0a06148413e8a8905c610fc51680710c2e153c4598759111e140c4b685af08d62d7c155856b03c21424254869714ea0dfa057c88f13f61d644b687750df213fc057428b8eb227ec447850312da22c425682ab11ba1fac2da81e1096212a414587448dd324442d6469d97d6053466a8cff0e361c5c34e8c71064a2cd431cccdd046507260e48a5e879b1f546ef88d11be61bc2143c46114d60f3414341c994b618e40e4874314ba118420980f315920c8e11c828308c20c6437483228e031d0c209846101e62b2411c828306321ba419146ff959a03742b5432381e60c8c11c828308c210b41e683dd14d60a1e18681b7050d166623080f315920c8c141808d011e13b4216832a839318e40e48a5c885b106c21641c988c2016c52c81c90857295c37e839483930a0c18e8239162a) (ReplayFast.packedGroup 6 0x2ffc4d081d71d46043c0088a5f14b6022c00688d303da296c751810f002228d43c8841314be234c06a8015041a111c494806d00e209e449082e31bd625b411189ef03122b6c446862f0a66007400f804d032a083c27e857d114e14ac3ee86f50d3624f455d890a831333fc6c38beb07da297c0458bff1342003446980d505b2054c07084e5065e114c17184911c2a27bc7328cd50aae286c27c816714320e6406c84fd0afa31c4463852b166a26bc0828d8f0a2216943438a6902e6320c17785c30f861f5446881890a7507b63c8819683af366c2e683cb091603ac3018c7106be2cd40bb84e50ba20cbc33a8a1b0cfa2cc44b0868714d206dc4478dd709961f544688cd519ba08cc03c8b070d2106de52f808b0992161c51a896d044627bc3ef857d0a661ccc38d8713036207142bc850704861d3c59282fc832f035452f801512da0aac46384130956138c73c89a117fe3a8c7328beb0ba631c459a8cff1b0e0fb407084e5065e114c0bb85d1143613e470a8cd5020a363c28885a50be6209c02f8cbf0d1d0656564820d088e24a4038827912420b8c16f831d0116000c2bf84bd022615e404e872316b20ddc0d88195036e0ba41338a6d090a120c13f418981aa12446c3869b0d76375c5838cbf08f60c9c5a1417383822d5a0b3c533122904262588915021215aa008ca3512da234c52f89ef14b6004452c8cff1b0e2fac1f68c8503a213941978453001a234c06a849104f237ac4b689ef1086039c045863b037e2ffc2b3871b036e32fc29989a1080e26cc3058a1b1b1e13e428885a50d0e059c223879104a21f243ae87550eb21d3c284843d0a0a13f410787df09621b3c44b8141056625cc16f83f707c60dcc174401194ae13641ca8717096a16f45bb8b8b0d0a13dc4a785ef04321aac299821f03ae24f4008416792da27bc6c3816705561f54010832882cf399473c84e30cf5043e751810f0f22013a087c8d301aa27bc0878dd714b605cc52c81c119fe361c5f583ed190a0744272832f08a625b470a8a5f1cca003442180e70c76022c0df81b717fe159c65f89a1080e26cc3058a1b1b1e07bc27c85110b4a065c52c84911bd6234c70a8a5f1b0e111c0998d9b0b9a1e440c483fb1d1e3a442a0843702cd065e73c84e3088905ce52b84d90e2e2ddc27b853312f105a635d85b5134d059e1d0836c82672964065844704d9043e52c896d0a06223c3ac8a6f14ae296c31d871b0a66043c3998ac481ab27bc52e80470a06223c35d88210b6a2cb4068c1970f8900f652c8beb07da32140e8856713422ffc2038cdd0a7232fc2af400d807a28ec0064053931a19da01ec00d08ce26e44e789c914b600f452f8053036a0a0c21f8baf0d860cf44da40bf88ee1dbc2e0405381ae034c2dd896d07220dea01ec00d007a014c4a9839480a700f452d800d139e27344dc805307ea0352029ca5f01a206d4141800d0116014c01e8951053a02fa06ac3c901e629741c28753111e140c2998509095a11d42df817281a300f452d81b50e02166452c4053836a09f452d843f001a119c01e80f3159227244e789cd12a6254452f808b00a61cac05f8533026600f40da800d08ce297c13e8a5b011603cc5648053017e023c046853301a2296c01e800d08ce03cc56481b500a6254c4c8871b01aa1072068c4c9128225444a989351392273c4dc816701a2036427e857d16a21c6c0d881c5013a04a425c88a502d22e84165837a82671264041841d05ca090a05fc00d14be06d401e8a5b139226e42338a59132214cc047808d09da020c21681cc80a70c8c52f403d801a272401e80530912295c23b8b2d05e6003452f805314b6119c4e4803d026611dc26c4053807a003452f8a5b139e26e4233808b043a014c01e8a5b001a297c23b89c1139a26e405f80e701e203b452c82990b0e081c198808d136a29cc40e800103da2e5c121421d8f22227c14e8a590c7614cc38d8b530f19081e299812e817f014c01e8a5b001a119c52f8477138227244e689b9017e161c299808f011a29cc09783310506263c103824304ae125c4da881d1705081e000876f136a117447e412f8a0212b205fcac914be29640e0863b067e0eac16d808f011a06dc13889b5103a29cc53881ed06321b34103842d087204fc535812f091e0f441f2825d019a100c1d3890080a7296c006846714be022c01e89cf1372014c3c8889f053a296431d85330e362d4c3c6407b80a20aec0444053807a297c23b805301ce03ac0768a590b0e26d4000808880a700344e4805314b200f423b807b0795022620e824280f727344a782bb13d5014e4b6800d139a00f452f808b08ee02244e480530b0e01ec1a380510485014e006846714b618ec38d8533038225b44e489cf137204d402e85d50f2213f4282800d14be296c233808d0a6606d4141896d139227344dc820f00a6000c44b862f07b20ac448e881d08121d7436485bf08d500f652f8a5b087e0a3c120800d14be296c4e789cd08ce00f4147843f026629644cb80bf175e1b0c19e89b4817f29741c28533111e1d3425682e5043a29ea01ec00d139200f407380eb0796296201ec03d0f2206d452d800d08ce297c045828f087e27244e789cd059e00f43c885cd1b3606d4248896d1cca296c006846714be022c4d08bff051e37ac70a8ea31392273c4dc8cff1b0e))) (q (ReplayFast.packedGroup 6 0x88c4b688b900421e44024803d0a9e0aac4c6801d0a1203cc02e8587099214cc036854f055614244f789910e360ff412887dd041e1f2427b84b109c21d3c314808880db01b41fe871b0e2606c40e289450af202542838b250e9e1592036c54f117225b41558509131a1e4406a822313de0c0c24c820f0fbe235c36f84b109c2056c32f8411012a057202ec98d0a9e1e4452f88b901aa09e44b68a5b13de29644c885330e360ff412888d70f92281c279874f05be073201ec049117225b452f8a5b002227bc01e805d01a6035c2dd81d507221a141bd405d8092297c0088a5b007a104c079808b004213242c38447117203544b689ef0a66023c046805d0afa0ff438d81b1038a02744a28579114a141c02b89f680bb104c3c8896d074a083c3ef8787115a000c3b9815b028602c4208405784ae280c2df8922807b22e44f78a59038207fc4c887cd0e3600f41f5810d020e0efc07c8410809300842e68d9b001a22e406a849112da37ac52f808b13422ffc70a8e6519fe361c5f583ed1d46012475187911172015c20983cb0916013c075860318e2153c70a8e651bd6003445c80d5092200842e68d9b1b0e2fac1f6835f09ca0cbc52f808b13422ffc0bb85d10cea19f467f8a1b166225843438a69166a104c0db8cd5111e33746eb8233099601e43ea805c80af008445c8a5f14b6022c70a89ef14b207040ff80cb13c614cc38d803d1cca37ac45c80d5092217346cd8cff1b0e2fac1f68bff1342296429b84e5065e114c33e8c850ace101c2e88a1b166225843438a6907fa07fc0e0879104f225b44f78843197e05e46c7807900d223442a783a5041e1f7c10b87c9096215fc25f86cf112e1d3c2aa83af028209bc27b80570d15012673c854f09c6046c020801d01d60124245860318e20d7c0bb81b709ca1744447832f0cea286c6eb867d0996123428b84b2809317346cd89a117fe33fc6c38beb07da296464285371086159c2728cbf02f205144d983111b1e012433e8b310b49017658388d10d2100f652b801d096a16dc2394021801a22e406a849114be09e44b68deb14b6022c4d08bff002238544f78e6519fe361c5f583ed063a0054010823900b60c1429983190856245418680f3159200f40798239063a111c1f4863115460f1416f8186807b39e42a784e300ba1d14463850904b213f41fe815314c21c6c03f8c71132213940bb8c83065e174454a8453143633546c784f905de14442d287c30d0e01a453488d10d522d1474d82d106d60abc2e386e51cda169c65f83268043003452f8a5b011600840cb80210826297c18e88b901aa09e452d8011088e0834494806d018603c40768a49103a00f427740c3917225b44f7805d0a9e1424299800d1172035452f8a5b002a27bc4b68021082601744638cff17d60fb40458bff13420b640a980e100de361c2ab8a1b09f20834223892900e22a8c1718cd51d4612446f58e151cca081c1068a5f088e24a403884130446022c00184bd02ce044c2bc888d01861cc40ca42078e8a13f41fe852b0e361c5c34d863b18e232fc35d8c830d3a0c9c2b88dd71b1e190c3e1848d0a22191c0348b070d0e0e0c468847a832f1e4445c8196830f061c560403d80c60c12010ccd51d46003445c80d514be296c00a849112da37ac04589a117fe38544f78e6519fe361c5f583ed14b232140e081ff0a6e13ac4f184df00de153c2718a1b0a661c6c4638021003a13e46eb803d0266123428a81ef1cf212ca0ffc10101ce0e520ecca9b14bd004652f8a9b002107564f7896d0b0e24942e040118022153a0e1c8d313de16ec55d81d501a625b42c38925159a0dea0bcc0e111de33fc2b68a9502f231ba0c4c9f314bd05e6421817883070bec284805b122a093c286873309021c4c38c88a10dc501267328e7909c61932008ca5f0022296c04580490312296c02484770022234c0c1858700f6208c22082bb159a07620c4c791113e0a7452c89910a661c6c128878c830711dc52c805b0311012652f8a5b011600441dc83ad0776234c06a896d13de09e40ff8a5f11a6035413c8a5b003a00441dc83ad077625b44f7805b002a0c742998167060a0c3415586ef0a12096427e873308ea079c457871b009212dc0d88115136a01640e1818300cd07fe3c881ff14b2161c4cb84c90a660aac2848207112e056c13788ad11ae120455387a90a0e1b9a103c96d0556142411189ef0fbe13f439984750e361c4c2df81b11576071458041ff8f2225b44c885330e360ff44c687df11ae056a0c1c155048900764f78a5709b21c5c5bb84f70a5a25e2008c01108ee060c2c388d303fe00740eb41ff802211dc469896d13de081c59685b516be07fc3d185090a66079a103ca5f0116234c008818312da27bc2998737143215f4286889f090107b63c8829c83af01ec5a586030881062626c89ef0c761c6c299801e8307234c0088a5b08ee13644f78a590c761c6c299801f003a060c52d801111a6043a0c1c89f04a21e32087ca59038225b44f7847709b218ec09a871b0a66007c00e810f08ee27bc00f801d112e035452f80030afe1f740c1875d0099060e4b688ce821f0ff4107404d84f2060a00fc96d0e6621fc50c824f165a16d40ff401d92da1e841a840119d46003446980d51c2a297c7328cff1b0e2fac1f68deb0922043c00884130116) (q (ReplayFast.packedGroup 6 0x297c046808f14ba06845ff82791bd6385467f8447042609ec0358301151e00dc16e8153152a01e4583807a80ef39e426b8aed160e01e465f81f2802b104c4478a5d034226845ff8a5f04f212446eb8deb09c6385467f8d8717d60c74058805b0c5e00541308e791d46122c5478c7105c2054c54a8d8f03de1f54468839709ae2bb45838827197e15c2027ca5f011a023c2998a5b0f2200e444b888f14ba068456d805d1386104c4b689a117fe09e42488dd71bd638540088cff1b0e2fac1f681ff0a6e070431d84e50e3632fc1fe81451366286c27c848d0d0e013c4478a5d04f20c74317826304c2099440e8a8f018a1b2c09b404f89961f544688397009e17a41008411136a2d8c1378ae4809f26845f58bff0a6e32fc66384130c761c6c0088997001a27bc2718cff1d460f2c245804f0c5218d463886cf166a1f4c0f985bb00f2030c56689bf0002084c2fa405d92da00e44478a5d034226845ff84911bae2b6c6f5800d13de00442718e1514be33fc6c38beb07da296464281ff0a6e159c2728407065e17442298a1b09f212343438a5b0382278c299871b07fa017452b8c6f0b7a136c03b817903de1f544688397005a01e4583838b00f63a8c0648a5903821e4420287cd0cde125402940c99cf22bb474d82d106d60abc2e386e51cde191c321885d05de335203dca5d03422ffc2488dd71bd6385467f847b0c8e190c42e8cbf0ae100b60468533112e223c317802d103901de3c8896d109a29543e9405d94be2964046808f038237ac4478a5d0922375c67f8d8717d60fb444b81a113422ffc29b84e5065e114c6428567080e174450d84f9091a1a1c13c84e31c2a003412a8843037e05e40f787d511a20e5c02e8e7900ee223c52e8279112e18bc065881c80ef01e45838aed09ae3a8c1e485e9040210444da8b37077e0c5c2ee845a80bb0954046808f14b209e4223821304f601ac1808a8f0fb61b2c04b83e312e500e652d807b082600e452f80110b0e023c046805d159a000407b8213019a1db424389c50c9101766c38a5f14b6022c01c805d1906159c03d841317d6053467f8bff0586335466e82331b1e13ac50d8511001a00440798ac90b0e1e4403e8077011e02342f4841301e60f2418e8239016e0f041df827904aa0fbc134859c80ef01e403483ed00de13e42d285151c2a23441cb89971bd6138c65f86b101a2023c04685e90a6603cc1e480c904261044148822b0da6297403b83670a061f142a3847481a339e433c86a900be21742d38aed1d360b441b582af0b8e1b9473780450112124432386431bae019405ec0bd0485022652e89a7008d0116301841c8073297c52d808b00f6265c1e5838f12da161c51a8533011e0234022841301d6088c2648011132e15f4399803d0e361c4c44d81b1038a12e428382bb00021d3c10982b90ffe1f4401c40458fbe011456689cb090d011652f807b14b60f2c0458ea3001a122c6388533008a25b420989ef0c761c6c1fe87df0b76071c3e584f711d21d3c15d404599061e440448cff1b0e2fac4d08bff01b6193c4058a951b1e33541c38045197e361c5f58bff19fe268454a8d8f02ee0fb41af84e50ba2286c2888069065e114c27c85a50a2a385446883970c9e12446f583270b4e11ec32386431bae1ba203dca5f14b2296c02e8a5903fe296c2998a5f011607044f1871b07fa245467f8beb07da32140e884e513422ffc2b384070ba2286c006842b108632fc3058d8719fe2fac1f68a59190a0744272832f08a613e46c785110b4a14542158cbf0efe193c421896d1d4626846f58e1502361b7437e85ad18e2335452e8dd705de093424881ef0f86190c6f085a70faa191c057807a80bb00440ff808f011a01b42f485330382278c38d83fd122a27bc4b6842b0f221dfc10080db0b7603d42088291136a01744c686cd0dba1dcc47482c702d6281c4ff8a0b137e1ffc3d58aaa818737ac353845902fe2c1c0b985de80bb27bc52e80470a06208422c868100b902de52e8047103e030a016ca5d04f229640ff81c1018a278c247871b07fa032c52b85bd09b600b424a80b6819729640628a5d04022cbc1a983550569030e4b6831d13de297402385030eb20a4c4d3882106f2095c2da85c1136a23a41018211151e14d412740bd92da1d644d38561017a1b742d6875e81631764109409d8c061072044c04f146a161c4b6822314ba011c28181af103e20841bc85c1057628544ae89850bcd01ee1cb847a80ef29745b9804680db08e434c842a80bb034452e403d87fa2b3c0a8402181ba090a008c1d914be022c01080110a9e2844459805d093e00f4299818280bb153c52f8a5b004229640e081ff13c614cc38d805d14b622cc010854f021d0176128879103e1015e23b858700f6208c0368440807b11dc2c380768023297c0458021007a004423b88b903aa07b2008c03d0826297c52d802108ee0bd400889ef00ba03cc4b688b90b0e015c03fc08f050a26d4000807f046d017602e803c80ff0dd4121407783ae1e5c596806d8576107202ec02108ee012645c843b00ed00f652f8a5b004227bc52c81c103fe278c299871b07fa22e401e802114be004452d8a5903fe07044f184770a6622e426c871b011a032c4f7848f0a9e041c00f80f9103a18ba01ec89f0f2200d43c6402194be296c045801113de) (ReplayFast.packedGroup 6 0x296407380a507f204ac223820d12e6297c09c809912be234c19980d48047003452d81610046297c52c8469011e17b2011ca5b14be00443ac800d02c627c40af8ab114b2039c1f988b510a6140c447816512da21d418e8533011e26d43a3829104062b140a1814b151d007e462805c8023076400881ab00190046006801102c6296a008c0110116297a008c00d14b6057c008802905ce11dc2c38023001a296c0af801f005a2972011c04f1422263c52f8533136a000412185cf092e21e442c885f15090046014804b14be003452d815f02c22074317831d14ba12446f58dd719fe361c5f583ed197e1adc22980810de6174450d84f9091a1a1c4d08bff0052007c0138ea309c602740848e15005a010c0d3819f136a335473c8c71157e01dc1a7835700ce363c0f78023023200ac0cc86cb01860044583404b94ae009c02140298052295c4ba871714b2007c006816500a2225c52f862f03fe16f411a84db034626d4025859f091e14140a3814f134901462158029801a297c52d815f02c22074317800d14ba007c0b2802714be296c0288e791bae33fc6c38beb07da296464281d109ca0cbc2298cbf1366286c27c848d0116159c4d0884317fe05e40f785171b1e38544f7896d09c63a8c66a80d10052193c2dd805f104e377c34480c30c8a0c9c63884b50e2e04b437e81cf0c4500a652f8a5b0116335400f8e15001a32fc0688dd719fe361c5f583ed14b232140e884e5065e114c4d98a1b09f2123452e85671342210c5ff817903de145c6c781611562138c07380271d4614cc0478915016239e4024805f0052209c05f40518bb20292024ca5919d206640b8813d091d00a66c38327005231c438b83fc805325b43ef401f801a059445c80290a66007a014ca5709b21c5c27b859e803f009c014801f08ee0122014ca5f001a00a411d8235102e296a014ca5f063a297413c84911bd6007c70a89ef004e22e4732822319fe3a8c6eb800d011618bc58a8029011e245452d815f102e32fc1018cd500a22a3c14f82e303c6070c02b80d909fa15f41fe8a37115e1c4c6388131174201c4240852b0d362aec04a405792da1f7a00fca5f003e08ec0068235102e296a00fc5331c2a375c67f8d8717d60fb452c8c8503a2139419784531086297c52e808b0ace23bc2e88a1b09f212344d08bff14b605e40f785171b1e039c0068ab100e6015c0138ea319aa18bc7328a69197e11dc4d08bff13de22e44b68d8717d6245400f871718e20bbc4138ddf0d12234456280d701b2027c51b86b50899007e4b6800d02ca235400f405799fe361c5f583ed14b232140e884e5065e114c42180e71c2a297c73280271d46375c52e800d14b62ac465f8133198e26cc73c808b1436138c2b384f90c16123428a8056804f009c006816314b5009e0138a5e80af126c0f7802b9bd612443ea4027804e296452e802b004e015c52c402b88d208e418e815b04f214cc48a8b15061a00340cf808f034622cc20980f312da296c0af88170be2080c155854f158a2a3c28484fd053e079c45787d7096e0ec41d68059022a2ca40aa8142804f009c3028004804f00ac42180271166138c73c8dd717d60fb465f86b71b0e33fc229808108d208e452e808b13422ffc29b89b3143613e4246896d1c2a27bc006806d0056009c459808b12da27bc00681650b2e28444a0880300c6296a036cdeb09220c740ad86870052023c03681671cca0aac3a28a3714d213f435488af18e22cd40c6856d1b1e07bc3ea88d1168a3a6c16881a5055e171c3728e6d160e209c02f887b19a9018e234823915620584031808f0d31018e508831b0556142442b885110aa14cc2bb846f11f900ae23480da804f08e452e800d004e297423b88b912da0034015858714b6057c03f402b93de003406e88b914ba07fc0158a5a804f062413c831d041a2c540478a5b02be205c2238063004d029655880fd102d00ae11c865908d20fcc55889730886057c0b080fd01f604ec54c8285040a031c19583190eba02942188b25073e00aa06ec46901b708e4317842a81a72fac5ff89a1099903466428a591342157a065cdeb0c4d003600680cb000a1d0c52c40cb82b20032064c32d106a0ab205fcde10d1223441cb80be818f0a0411b40bf8c8a02fa061c8d1072e02fe57684d707c20d6a03dcbeb134207ca006c8b9001901de66a8beb06be2ffc59a81770c7101ae0bb8cdc80bb1794301860903f901465cd8b990285013e4c78a110b9202fc47e4043932e1e444aa4011904e017c245856e801b00340088056805b297c2ec89b48023004454d8a5e8023297c52c81ff14b607044f1871b001a14cc23b83fd007229640ff8a5f14b607044f1871b0a660ff4006896d05ea27bc008802d0856245406386dd163d00e644f879108762844225898d0bc2090c02186dd0b8a22a201bc82300a1005638b85bd0d4100360068a9b14bd003600884e31bd600e44478a5d0922375c67f8beb07da013c0a684e503422ffc02e84130586174450d800d14b6297c047808d1906361c197867509f21234343801509961f5470a88d1072e26842b3803700d639e435489970f2232fc0f98079160e2bb474d82d106d60abc2e386e51cde191c321885d19aa1ac41e9805f18e208fc33c406b8456084a01bc1a117fe37ac2718e1519fe3a8c2458c7100ee)))) (q (q (ReplayFast.packedGroup 6 0x1b5c52f40b7899e1b82027c463009d02c63628a5e814b115c12a40099142002204fc389098102760a284c081330aa4018404f8682013a03dccbf17d631c41af8cc700f6295a04ac0f30b5101fe64b8c9902ae148a03ec4f1089101e61e7834312fd01ce6cd82ef05fd01b611689b480bb11dc278805c80d32974006830b04f21b1415e8a8080731c5c01c406794ba140c187829b0745018e0468a5e80bb240c3b58477085101265528a5b0382012202cc22115ce269a02bc82113250126024832080a314dc0a6404f8452172a025cb9904e9012640b8b228073194c25782d4806708bc4da402994ba223c0068253048e1d6c1498b148047297c008ca9b1565003600881ab00190046006801102c6296a008c00d0352008c008800d11721e44447816500ca14cc48a8587111e011405e40118046004440d89f10a06223c00681650446200c5068a0102fa1f92008c02313e2140c447800d02ca004452b84b50e2e1df415f849d074a1e44346401194be022c0148ea30046385452c8843002217346cd8cff1b0e2fac1f68c8503a2139419784530cfa32fc4d98a1b166225846638deb17fe159c4a5860b0086363c03c851510ba01a42d388d1072e252c63889a11c2a00444c68791197e223c2e68d9b1b0e2fac3ba847b0cf20b1466a402994be022c6c380111b3633fc5f583ed14b232140e884e5001a296c65f89b314362cc44218cc70ace182c6c7807900d2173419784530cfa258428a80231c2a23441cb8a5f1296010c42e85a718e226845ff815f02c21ae44c687911bd6223c27187750cf233541628e6f006610cc7328e9b0bfa00a2011ca5f00460044006816509a228d4016c8b908761e441118477113e112c3c680390486147c0e44027922a19e2011c08b005a29742488deb0022375c67f8beb07da009c638835f09ca26845ff8b35080e174450d84cb0faa17346cd8d87065e114c33e848d0d0e295c3c8899711723854468839700462b6c0248ea3079632fc03d8079160e11ec065885d009620d436785710c52320a025ccbf002219e402f80d319a90126011889700221e440168a5d04f200340248a5b02be058435c826f0b022d8a024c023112e2974016896d1172161c3c884c904f2003452d815f02c21ae40ad826f115a14cc4da854f0ff61ea41d280010a122d7c5148242804729742488deb0022375c67f8beb07da009c638835f09ca26845ff8b35080e174450d84cb0faa17346cd8d87065e114c33e848d0d0e00b470a88d1072e265c3c88a5700fa012c008879100fa29742488deb1bae33fc5f583ed004e31c41af84e513422ffc59a84070ba2286c26587d50b9a366c6c3832f08a619f42468687005a3854468839714ae003402784e314b6057c65f807b00f22c1c0118cbf19fe00444cb87910cf23354024402390ba032c73784330736008c7418e79045626d2027c0110f2201f452e84911bd6375c67f8beb07da009c638835f09ca26845ff8b35080e174450d84cb0faa17346cd8d87065e114c33e848d0d0e00b44b68e1511a20e5c52b8e65197e01ec03c8b070a9e0b0406c8a3719aa034c02f885d019600ca025cea3197e01ec03c8b0708f6032c42e867900be034c66a404981a6017a021ca5714b2210c64289a117fe31c467f8beb197e15c2016cdeb1bae00445f589a1004e31c45ff8a5714b2210c67f8c85152a01e46ef8df314ba124465f857110ba190c12f83ed06be139459a84070ba2286c26587d50b9a366c6c3832f08a619f42468687015e0e5c02180111bd6375c5f589a1004e31c45ff8a5714b2210c67f8c85152a01e46ef8df314ba12440068a5b197e15c442e864304be05840af83ed06be139459a84070ba2286c26587d50b9a366c6c3832f08a619f42468687015e0e5c70a80cb1cde00cc2198e6509c600b2021cea308f6385406540339cde10cc3338e9d09c6008a013c08b001a296c0b0815f004e122c35c8717096a25d42fb879103ba00cc0ad88ad0a660942019c79112ea12d43e388010731009e0088cff17d6296c65f8bff134232142d9803318de063401d8079004d00ce0088cff17d632fc5ff89a114b214dc64285b3198e210c3058079004d00b61cd80cf005321b40114027802208843c8897514ba12446f58dd719fe2fac1f6800d14b632fc0408bff1342296429b89b31436132c3ea85cd1b36361c35b84530cfa12343438ddf015e0e5c0b0815f0e2e12d413c81650b7a22e42cf816f19aa13dc0688027112e385458380290d7209bc4da800105f2090c4c685ab0a1500a6751847b0196217402f864f167a1f4c46780030eba0132013c717001a05942cf84f713de16f4110879102f61bf439f807d0065008e1c5864a8023008c0088a570a661cea011c02303560032011c00d14b600440b18023103627c40b288031421008e008888f005a0034008802314b6297c0138587111e00a2016c533122900a645c80b6804f297c18e816102be207413c8b1505462a3c10189b480470044006816514b6058c4f880231036200c5084023801a008c52d802719aa296407381631cf233fc65f8ab11d462e245f583ed14b232140e884e51366286c66388430ace182c6c38d8f0a2226845ff8011129631c4177882700d20cbc22984f90b4a145470a8503111e003427180c30a66169c3a38049064d009e558813502be) (q (ReplayFast.packedGroup 6 0x18dc314810906d209bc3a2886b02320ff201ac2230b0e1e444c6800d0cd6162439680350f6a1efc27b8685149e154c45184a082ab088c0068a5f001e00442648791131a09e418580b104de22b414687fb0f6a1edc3ff895d03ce18d436c84bb1209053e0248e78803f296400f85f7118a1b6a0a6c16314e62eba0a3c96f0bee00e42de871711ca04c436e411189a6296200fc533003d00d64c7800d0f22288c335876d0ae5007e52f8a59006a0444232846d003d044601a800f001a2acc52c849e815b11dc0fc403594be2a6c641800b17d60fb40a6855719fe286c0068a5f001e004404f84911bd602b46eb8b6b1c2a31c452b8a5914b606844d080770cda00ac4688397006a02ec08881671be6299403786b31cf100d670a800f001a297c0088cff17d60fb40a68557143602b46eb8a5914ae068463889a100ee19b401588d11906002c04f84911bd62dac1cb8bff19aa051c52c8045006a13c44c7819d006a296402285870a4d051e06d8a651be6059c1e98cbf01a504464d08bff18e2295c6418a5919aa2fac1e98cbf01a502ee52f827902c610fc57586c3067a26d201ace15001e003452f801119fe2fac1f6814d0aae286c0568dd714b2295c0d08c71134201dc336802b11a2320c005809f092237ac5b5839717fe335405d8035139a010201ac68509ee27bc31282e500e21e4452d843f001a297c007801114b21324462898f006a0a9205dc0db14ca37cc0b383d3197e034a056c00d14be003c00888c514b202b4232846d00ae02ec40f8791148d02ee52c88c500ae27c4007850f07fe04f4278835d148e18241db876d0bf620c43b689f10a0629644c784c9154e085444d843502ba15440c08508815b003452f800f002229644c784c9015a02ec416881f0576161c2e08154817702b452c8045029e161c12140ad815a27c4006800f14be09e40088a590a062314342882113b21894447800d00e21b7c264898f0f220a5c15282e30f5a2102056c041001a003c52f8151002229640318017008a055c52d8279118a223c2818017139e189403885611382058c21f8a7113722964264898f028e02ec056850314b2263c4a7893102c2156c298853f022207820a3c297054a0b8c15389191082105c0a387570d8e24cc127818502c1055e0a78587048505460478a5e829727ec1b04147916214c20a1c00d14be0a3c1058066801f29744a5800e825f27ec45887170cae0d842968114816f231430686810d0a13c40b2881b13e228443b8898d0e2e140c225889f004a02dc206824f076a03b652d81c10bc62d5a007c00f02a2296452b800d14be023c29980ed0092284452e881b13e20ed409740ed94ba0a2a010c0e714ba140c46280ed0c1a1a14309871b08960082076c81b13e223145088b4714b6140c0de871b08ee112c010c0a3159a008206dce6509c6052a054ca57108631c467f8beb197e05aa037caed0d5e138c0a3400f94be231454d800e808f27c438b852916ee2d3c28480470a5e2bfa007c00f12962972023c5031191003e52e888f02ae29740238cff17d6054464280fd07da155c50d8a5914ae210c63882d3020a297c0068a5b02b6010c06e89a117fe01bc2078cbf038233546f58e150a063754271853301b609cc09a808f101e0354054800f1cf20de43a380ed0faa050c5f58107146e26341c789bd05d502a60238a5d103e27c4281816912da20a405484a9055607820a1c8d1072e20dc3548df3028503b66ff883f0b1e28942d640db89c600340a88a5914b6056c4d08bff19fe2fac64280fd07da01bc2ab8a1b10860b4c082840f14be32fc66a8deb1c2a375452e8d9b0cda059c06a8df306de23441cb816b0716036c1b582af01da0f1c5768e650d6639e20b5cdeb14ca2e046ff8e0105da190c44188c7017d056e0458a5e82af297400b804681af056c06b815682cf366c33040c58382023c4da8817018a2be434f41618992186c150861882bb140c0ae81330ad2158c2a8415d8a5a1a142ae415b9baa297453284dd02ad04ae66a8c7119fe04aa0abcd9b0c81055600689150f2210bc53d867682a707ec10d414394ca036c576814282a3297402280470b0e269a0a7c4f109cd052e20c83c7028f036c0a1c0ed098904f64628a351416277a033c06714bd04ee2ca8adf062904e64628a5d14be0a3c4c78503001a005c4f88a110412089c18e8b15112e12940fd88451096211c2408a9311f901760fb87670fde01745034067844e2eaa02ec79504dd00260068a5d14be100402e822713e2005c00487170bee140c147831d162a225c2528067035e218c43387bc826704cc121413782ea093c0fb851880e7231c0a9825a8097366c0068beb00e6012c32d413389e22a9a098c4fd02ea1a7a096c341050621cc20f8163083608c4079809515920f6c1f383088257017c65f80d2823709dc0288105055a33fc0028c8282331c6c31d406b87da014427289b319aa09dc03583110b422a5a08ac7170985044e2e685a2821f1734061410d85de017c6388b77146d04264cb84c90512293a083c4790ae2364417b40fd87da07440a640fb9d3a0b4207cce9d0b8d03d674d82d081e33a6c24940ed9d3616c2075ce6f1d050386736866681bb364428840db9d460c1a06cc51b072503562468392819f258434340c782ee1742061c99d1bc102fe31f865c817b) (ReplayFast.packedGroup 6 0x21241f68cbf010201444d986b70712103c06c8397001603cc00683cf00de297c00686b31cc9018673c8aed0d5e0184039c0eb01f60dac15780f91d2e138a037cdeb17d629645ff8c83134233540648dd502ce37cc0058a5f002e1d0c2348cff001a08c470a8cbf077e0dc4747805d0082012c1e3864301260384030c6471bfe380441f82ed1112220c039405d8016297c234800d04620efc0188017118a015c01480650f2222b45a48af280a71c5c0058083014d00fe257806e8073002c0418acc805f2994349816a802f005c01f8a5f001a002c590846114ba014c4488a5d0016273c4e6875b052a002c00689b5069a2a0c52b80310129005e01f8a3b007e273c00b802f150602cc52e4017805e00fc4dc89cf14b2002c4e4871714be254c49a8ae9002e2e2c5bb85bd00722de2017c03f00ba00140058a5f005e0d2c1a689b4805f27240068a5714be002c31089c1046203a44c6895116720a3c051860f07e200bc058831700f6296a017c00b14ae297c006860f07e2028c4dc89cd139e27044e483cf046203a44c68621051e118452e8503039605b42848897060a024418b8a5714b610fc0de81c102c6105c38d8061031e047c017405d807e28ec01f89b9139a273c0058a59001a2ba452b80f31336297c147823108c2254c4a8893514b610fc0b18533011a023c276841700ea002c52f800d14ae0f3c0798a59051e1184574899b011a023c27682d7099208c404c850302da2244182826f00ba1fd409481c513c61c6c0e3809b0a12131c09b407594ba0c2c05880bb04de1fd42ad8129038a278c38d8250807f00fc002803f14b21c3429e867f0c0e1c9c383403f94be002c230800d00ea01fc057818b1642014c52e88970a662b2c01f40af815e01fc03a80b394b6002c52f8461001a03fc11888c50106018c04784ed014602c418b831f051e058c21f83f500f61c5c20b89fd014f16f41108acd11921cd405340af80fe252c52e40a3801a002c11883c30a8901fe006807514be002c11881b500c602c404784ed001a002c14780ff14ae0c7c18b860f07be296c03dc46102c6289c2168286802f0034005823114b2263c19b84610bee04ec38b828f0992296c0b1843f07ea105c041840114ba27f42b585030986005c0a9889104de017409b85090d4a187c2538acc80eb00345748a5900ea297c147800b04621c5c2de8a5b13de01fc18583f50a6609bc098807a80ff01d45438a5c80f716f44b785f7007228f203ac00d14be002c2308a5700ea2c840298a5d011a023c276809504a600c203ac00b010600345748a5909922fac1f68bff13420144272832f18e2031c67f8a1b013e366c52f823108c2295c4c780f309c6320c2b3828f1c2a37ac0228a5b0ad6058c21f8cbf00f6244c0da810309220c2c03180b1062604b401b8e65011e09bc18f83171cf229a42768cd50d5210b404a8417018201fc04c83d31bae00b40b3802b015e37cc5a28a6510723a5c07c80f1034a1154065865d0c9e00f4285406f8afe1552036c44b0146090a034c60309e22b7201bcdeb092200da020cdd501ad002e00581590081019e2518414802b0054638405394be0a3c033404981c61fbc09181248083002c002874314b100de2e680ce805b366c4248112801f22c44b682ab0a061aec447837f0b6a01d2005c00b001e00340118037089626341c78acd146a00b201fc115029500d652f800d016201a41648358803f23144ea84d11046112c566401d89fa0312008c0450265002e00784911bd6007c66a8a5b19fe2fac1f6800d14be38540088d9b006a321407e800b0aae286c04f8049034205445ff89a1129611c46eb891316d618f401588d1072e007452f8049001a003c008879114b623144c68633003e1b6c0a88e1519fe2fac1f68035190a03f42ab8a1b1b3633544d081a117fe11c4489894b1bae18f401588d10016027c2488deb16d60e5c0368611197e0da4068867900be059c020401d98de00745328df302ce021465f80d0803b296c4628791131a18cc00f86db020201b400e800f001a150c4a589750e2e09e40e0806f1cf22a942de89ef136a205c26d8335016614cc36483fd06ca04842c889f5007e14140768052803b153c00e406d92ea1c5c52d88c5001e0034299808d07fa053456285ff16fd012652f8a9b00da00d4642800b17d60fb407e8557001a297c007801119fe286c04f85cd1bd612446cd8c7105a6007c52b8843020a244c0678cbf0f22263470a8cd5034205445ff804313422124089802b11a20e5c05a80491cf201bc5328df3106e030c6eb865d111e19e42998914816b268465f87910b9a26345f580db14ca37cc41b80c31bae1974281888f0a661d1c33c406d801a297c007801f14ae039c3c8898d14b6231423281bd02a21c6c299808d07fa05344b689ef06362b1446b891506d202c435f81410496092407740419be6299406d814f00dd00d652f803508da010201ac01f001a297c0078011131a296c46287910e4a295c0738279061606840a88533099200d40078a5b14be263446287910e4a295c2998151003e06f438d808d07fa05343b189ef0c520da43a24035844600d451a810901ca01240aa886b049601b431d80b50e360c0435e811707fa02e40a088f509e60da43ee892708fa19da084c791131a003c006830b003e296c2a7876313de))) (q (q (ReplayFast.packedGroup 6 0x2bcc4eb89dd03760522003ca59190a034442181c107be159c0bc819b0cda017c015816711a237cc2ed8a6515da1abc03980cb017e31c438b8007014a03cc18f8279012e0adc0df815f16c5001e0d688f5084a1f745c8813f0b0a06fc0d9800702ca064c15f40039cca38540028dd71bd62974248800d15662fac1f68cbf0102002c1788bff134201444d9801919fe02745b58a691436005c4f788b309c6297c118827906160c1466a83cf00062544007884316da39e4354801509c6399470a80051bae37ac52e8491001a2acc5f583ed197e020400582f117fe268402889b3003233fc04e8b6b14d20f3c52f8231001e2db473c86a9002e27bc0018a351462254450d898d116609e41858305114a14cc66a87f51346051c0ef8c7101be15ec336812b0056059c4688df3168a18b200acc8501a2159c0bc866d005623445a280f506d60abc2c18e97107229946f981670ffa0432007c01713de002c00189350ab6254c4a88e651c2a00146eb8deb14ba12440068ab317d60fb465f808105e22ffc4d080511366006467f809d16d629a450d8a5f0462263445984e319aa1e2c13c830b060a22942998a5919061ac409487f5134613d40e2814703be19b4638850900560f4c24088d102ce01c420c8df314ca0f1c07a836b055e160c74b88391cf213ec01940039cca38540028dd71bd62974248800d15662fac1f68cbf0102002c1788bff134201444d9801919fe02745b58a6914360f3c52f8231131a005c4f788b304f20c2c18288a50a66335452d800f10862db473c800319fe27bc459801b028e31c2001cc8501a2159c0bc866d0056234402e8a651be6059c021805f021a1c5c2a18b3d0006013401f400f9cca38540028dd71bd62974248800d15662fac1f68cbf0102002c1788bff134201444d9801919fe02745b58a69143633543c58a5f046209e41858305114a296464186b109ea19b401588d1001e297c006800b156608c413c830b060a296445286850b0e0042007c00f09ee01a41ea400f802e27bc459800d00160bc44d08bff1566385466a8a5b092237ac5f589dd001e01745328df302ce00541e9401b9cca00146eb8deb14ba12445f583ed197e02045ff89a100a226cc04e8b6b14d2286c66a801700ee034c336802b11a201745328df302ce017c6748ceb0c9e1bdc285400f8016003452f808f01e608c413c830b060a22945598e7911e208bc01989f311f6205c4d1893707790016002808b14bd0016005800d001e0f84025802710b6297c002833b067226d2002c017001e297c02583e1001a009c0478a5b008239e40e08cd5004637541398e15001624d44628beb07da32fc0408bff134201444d9800519fe286c0a2884313e237ac732855b008e138c2998c710236103c016800b001e24d44f8855b118a14fc284800d01e6140c1e78045003500b6642804310a604d406e858f101e2dac3ea8a6911a21aa45a280f506d60abc2c18e97107229946f98837020e016c48a8198804f0034005800f14be08c449a89510096210c07983e1079e015c0168b6d1cf2138c732853309222fac1f68cbf0d6e02045ff89a100a226cc0028cff1436027c6cd8e15131a005c6f58cd5150e31c408d8913006e29a4354802713e2156c462853f0a12140c022801a804f32140218849022600ac4688b4501ea0dac15785831d2e20e45328df3021e02fc447802680af012c0078a5f1c2a0f8452d80570096296c52f802f001a002c0078935118a03cc4f88503079e156c29f80450a12006a02bc02f1bd62fac1f68cbf0d6e02045ff89a100a226cc0028cff1436027c6ea8cd50f16034427a866d01aa32146cd800d001608c400b88c5079e399402384e314d2010c0b38df3076602a446883c7071603d41b582af0b063a5c41c8b6d1cf1012e52f800f07c2002c079804b005a29642c38056805b0034005823100c6023c0164057808a0222025ca59001e002c49a800d079e03cc46289f10a06156c29f80450a12006e4478065081615ac2df8474801f003c0458a5e801f006c00b8a5f1172296c02b8065005e003a020c31d0016003442d8231041a01e41a28a04805f002c23480e9001a08c4047808d00aa17a401881eb102e080411e400f900a003a016c00b005e0032014c08f011a205c07b401b802e006c52c88c500ae100438b84c9133627c428185f700b201f4437813d0a1e18543de888b0845006e006802d004600a40058a5f14b2023c04685e9003500b65f58a5917fe26846388c8319aa32fc2b7874319fe0f4c020802c80372314281858702d2006a014c00d0046297c18e800b08d203cc11883cf077e00a4018404194b2002c52f8017118a015c00682310162229403483d4805f07d42f48512805b005c70a8beb14b22ffc64189a119aa03246ea816700d603740168deb1be60ecc4688d9b10920fb465f808100a226cc35b8389081e03641cb874319fe00bc0258e7900ba002c52f89e9008101765768e6509c619c2025c00b14be27cc020402f997e00ba020ce1517d629645ff8c83134233540648dd502ce01ac06e802d1bd637cc1d988d11b3621241f68cbf010201444d986b70712103c06c83970016297c00b874308d203cc67f800d079e0174020804b0c86018470a8beb14b2296c5ff8c83134233540648dd502ce01ac06e802d1bd637cc1d988d11b36) (ReplayFast.packedGroup 5 0x216c1a5834d1369001652e800510360002002c0010ee2297c006800b0462118c00180ff14ba140c4c68005066e0474289875d14b6003c52e802f14bd003e2998a570e2e00fc007839d13e2295c2db87170002002c5b2869f129a24bc41d400f94ba27c42fc400580021dc452e850313f622c400288b114ba27ec4c6800f14b5001652b87170b7a25bc0978529000a1a7c472850d0afa0094449888b0a661bb448582250971003e0058003001a0f3c23181d300021dc444f8a5d0a0614cc004804916ca001e52e80070001002638d870d0379000e0018a590002297440d89f11422200c23b86810701000e52c80010006002452b40058002166c1d1400394b200140014007873a1292002c00d0016013c00085330271000e0008a59001626ac4a88a5d000228444f8881b118a064457e844b00710006000800d0046000c52b894b14b9000665f8beb000631bc1af8cd50f16296c00384911b360fb404089b314ae005c6f5800b001a297c70a8019046211a40458cff0162018c0a88bff166a034c50d809d0076229418f83170a66268448980370002297c0018a9114ad00066eb866d005623441cb8221001e2964642808502ce37cc53280150bd204740518e7915da001406580010a0a13f44fa8013084e135400d4001918a14cc52d8717007e1f742be89ef0b7a25bc46486dd000223a43a580c48037066c05f4015931a231452d800314ae1c5c4f785bd12de029c5bb88e500021e6c0f2801d0db9003e52b840113361c5c2fb8221026613dc25a87dd06fa15f428540078006295c4a58a5c8007002c001846914bd001635780728007001452e800d00062fac1f68cbf0102002c1788bff134201444d98a5f046209e41858305062e0c7c2998ab31b36385466a8a5b0922375c00b8deb01e60064052808f011a1acc67f80551cf2027450d8b6b13de001c005800d000a297452f808f000602342f4823101e6015413c830b060a296c0078127005216343b9826a801f00340028a5d00160bc4264801714be08c413c830b060a000c047808d0bd227bc6eb8deb09222acc5f583ed197e02045ff89a100a226cc00c8cff013a2dac50d8a5b0d6639e4079898d014a33543c58317063e22942998e1519061ac400784f512a2254c5188a350cda1fd44d18aa7025200ac0ef857b0ee60714468805f0d9a176c0b38817005237cc56481b1019a29941d4871b02222bb435480730196005463882210b7a21c45668734802b33fc4d08d9b17fe335465f8beb017e00f44db400f800a29740068ab300160bc452f8231118a263413c830b060a13244528017001a088c3c885870fea2a9c56687b50ffe)) (q (ReplayFast.packedGroup 4 0x297c1188007000602ac1e78a570a8600d2002c0051166000458f890d14220ed452f898d0016007c4a88a31146a113c0008771113e281c08584fd012222743ee400980020114056400580160014001800d0842001c0008a5f046202f2002c003001600345908a5b001200144f788b100a5001652f8003001a002c047808d09da0c2c1188283162a00040ac8a57079e03cc04a80a1001e0f7418c8004801f296c52b800994be000c006800b0002284414189ef0462112c1858b15131a22c44528477010600e4008824314b216d4310800903721cd428540078016001c2348a5e800f2a1c001800700460032003c00114ae001c508800b01e600341e78a5f04622314306881b0a061dc444f898d004a003c3098b6d0a661c6c1c680490db9003e0008a57000e23143068681015a2962003c00b01e600341e7800314be08c4031830b00020a0c0ac808f162a13b416b8031014207a44da825708ee01b418c83dd000b01ec52d40038006022c52f400380060014005800f07e60034114800114ba206c4f88a1101fe140c52f8803153e23142348613126a2544299871b011e023402a855b08fe0b340338006801f000452e8a5f0692008405b8a56800b000c002800b01fe003423181db14be2974281800f14ae1c5c097857d0285003e0058463001a) (ReplayFast.packedGroup 1 0x2021c52f4001801600042348a5e8003000400180230019000652f800b000a27cc52d800914b20704005800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a00400a00000600000a000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a00400a00000600000a000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a00400a00000600000a000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 159, 181, 182, 205, 207, 218, 229, 231, 235, 243] 0x808a00400a00000600000a000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
