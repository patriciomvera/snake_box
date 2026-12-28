import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1a214427811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d432835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c32863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19623c45883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d236464889)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0x109159) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1622b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b235c2c857)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437851) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1d62bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1622b448831)) (.fork (leaf 0xaa14c22815) (leaf 0xc658523e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (leaf 0x1722a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x19224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb615c2a853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c457891)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43a859) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (leaf 0x16e2bc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac5786f)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235469895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11a804)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1622bc56891)) (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181e9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10613f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642a849) (leaf 0x12689c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043c871) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5582b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa15429815) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842e821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de2fc5782f)) (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6604c)) (.fork (leaf 0x1b22644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c457891)) (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021e43b839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d63346588b)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2984b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee35c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (leaf 0x15e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1ae15c29847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb2d5e2ba)) (leaf 0x1622b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xb615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4d88f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea15429815) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10a139) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14227c4e89b)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19226444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023045e8b9)) (.fork (leaf 0x10aa13) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe615c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21dc33857) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466851)) (.fork (leaf 0xde1a433863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a626c49883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e434859) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1a432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf616c2984b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17a2d44e895)) (leaf 0x16e2bc53827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc56831)) (.fork (leaf 0xb615c29813) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b234464889)) (.fork (leaf 0xda19431845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc54839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xb215c29817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635469893)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa25449815) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3ac568ab)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842c821) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8d6a236)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc214426849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c32863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19626c45883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1762dc598a3)) (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021f43685d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b45588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722d454839)) (.fork (leaf 0xf617c2e85b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1171b3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043f841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa15429845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346288d)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae15429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a31461845)) (.fork (leaf 0xd619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1742a815) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10c16f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e43a839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba344668cb)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf617c2d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2bc4f88f)) (leaf 0x16e2bc538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc53897)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35469855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4561234)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104131) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4781f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10815d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762d459893)) (.fork (leaf 0xea1742c855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19623445883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x202304588a1)) (.fork (leaf 0x1021842c851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de2bc4782f)) (.fork (leaf 0x107151) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xce19431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13a2444688b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b4558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf61742d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (leaf 0x16e2a4538a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x17a2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822c4578ad)) (.fork (leaf 0x1a616c2a853) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822e45b899)) (.fork (leaf 0xc21642a849) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043e841) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4b81f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac728e3)) (leaf 0x1d62bc5588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xae15429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2744688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746689d)) (.fork (leaf 0x1021c437869) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da3ac668cb)) (leaf 0x1762bc558a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b454831)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e42c839) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ba3544e895)) (leaf 0x1622a453889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5563234)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x102159) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2e45a895)) (.fork (leaf 0xee1642b817) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220430841) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469853)) (.fork (leaf 0xee19c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac578ab)) (leaf 0x15e2b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xf21d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb956b236)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ca1e5c887178e21fa1e2c22905a90f0e55f8ac316310f062a38b770a910efe2b38b7b0ad10ef64238b0c87770c2c16d438b920e24e21c2c38b070a09c204bc5430a96025c2b88278876f2b1c43e43b5850220fc3cd879487672c3441f8ab3152d0ec6140879b0f921e521d7c21d05b50eb616d8b6b05ad0eae241847f04f10ea657f809305ce03b21d3c5030be50e963a68afe873726b41cd43a3884a109c13843a1847a26141cdc9b104f50e263a88afe8703046c08e827886ff25544ac8272847b260411e898486fb3e4c7d14321864237da1bdc3211be90de61908df286ef0c846f84375864237ba14ec29d1a1d0dce14e8d0c86e30a74685436f853a34221aec29d1a0d0ade15b8d0086b70adc67f4359856e33f21a9c2b719f50d2615b8cf8857f0afc6714341857e338219fc2bf19bd0cf615f8cdc86770afc66d43398016334a180c30119010cde1808c7e866b0c0463e4333860231ea15cc2b918c10bae1758c5086630bac62742ed85da310a15ac2ed18810a7e619829f056a3092196c29f184105ee57d817a81672bec059432b899a2c2a194cb01015a0c9e278810e864b1074138407980f209c2191c11116010c866f580011bd90c7e445888d111e224413d83159296253c58c43099602043c015811285ef27dc4fc8272859b316462d86e6857f335c1408cd8856f33d467b87ac854333945a88ce6834f34440d38d12853b340c1488d048537330c6608c9716923262005cc8500160bfc1808cbd053631c46408c9100160c0415c8cbd053632fc6528ca7192e32646468c7f061231ba14dccaf195a319c5a28c6880170c5418f830119060bfc63a82f718ca0bac62b82cd053a0a8415b82bf0536002c7d08f9f17cd002e0058bf485370a6c60142bf857e303215bc2b718350a861508c2a853b0a7461d42cd859a312218fcc8519290c5618082ff057232a46558c97193232146488c8118e60c266308c59167a316a14fc29f181e09f4608429f853e304a180cc77050631e217fc2b905ee318a15cc2ff06020ae415a829f186a30dc6178c23184a307c609817918210c061768c4485ff0bac62942f785ee0bb41668c4685ef0bac62a42ed987a000c61f42eb989609fc62642cd853a0ae461c429d85420a7461442a1856e0a8460c42b7857e0adc60542bf857e0b347cf8f9d17c90b360058bf2857f0a6c60042b9853a0ad4613429d85420a7460b42a1856e0a8460442b7856e0ae47ce8f9b17c50ae60058bf0856f0a6c5ff42b5853a0a7c60a429d85420a7460342a185420ad47cd8f9917c10ad60058bee85430a6c5fe429f853a301414f82a11f2e3e545ee42a180162faa14fc29b17f10a7614e829f1f323e5c5ef429f80162fb214ecbfb05372bec5fb400b95ee2fa2004c0091746002a14cc0091742002a14bc009173e002a14ac009173a002a149c0091726002a003c00916e6002a002c0051652001a148c005164e001a141c005164a001a001c0051646001a000c0011642000a140c001163e000a13fc001163a000a13ec0011636000a13dcafd15f22c5213ccafb15ee2c4a139caf915fa2c42138caf715f62c3a135c00b15e6002212fc00b15da002212ec00b15d6002212dcae500150966567800a849729bc005424594da002a121c9e9001509064f2800a847f2474003423d9236001a11dc919000d08d64808002846723fc001422d91ea002a111c7bb000d07ee3dc800683ef1ecc00341f38f62001a0f4c7af000d078e388800683b71c3c00341c58e1a001a0dfc709000d06ee3828006836f1c0c00341b58e02001a0d9c6ff000d06b6366800283531b1400141a18d7e000a0cec6bb000d066e35c800683271adc00341918d6a001a0c7c6b1000d0636357800683171ab400341898d56001a0c3c6a9000d06163418002830719fc00141818cfa000a0bcc6790005054600386770009053e00386750009053600386730009052e003867100090526003866f0009051e003866d00090516001866b0001050e00186670001050600186650001049e00186630001043600186610001042e3258008820f191c00441038c5e0022080c62d001103fe313800881f7174c00440f98ba2002207ac5cf0011039e2e6800881cb13dc00440e387020012070c37f000903661be800481ab0dec00240cf86f20012066c3770009032e1b9800481930dbc00240c7867a0002062c33b0001030e19a800081830ccc00040bf8656002205ec325001102de1918008816b0c8400440b18326001204ec191000902660c78004812f0634002408f83160012042c187000901f60c2800480f7060c0024079829e000203bc14d000101d60a5800080e3051c000406f828a0002036c0cf000901ae066800480d3032c002406781920012032c0c70009018e062800480c3030c002405f8182001202ec0bf0009016e05e800480b301f4000405780f60002028c0770001013603a8000808b01c4002403d80de001201dc06d000900d60358004806301a4002402f80ce0012016c063000900ae03080048053017c0024027805a0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd62196c1a71a310b36166836f06a60cf467542cd834e345a15ac33309be0b3419882b5065a13f2314ced906563b5a280c5fb0c161402313c2e502ce0952293ceb11d6612e429346258dc226f44c2462184fe1b54368461f84fe021c03f46198c26148a0a9c2810a0e05740a944c984fe1322266c27d0999114e53484530ad5185613f80ab00fd088613f822088b315cc22c41ab850206ac0b981528c230024573460f84fe0f7a18bc311062d1766411820d198633043bd87750a7204d457f45778b6e0a542bb83f50bb1182623a8b7b08ed136613f80a9081e089c26c447388f22d0c23945ef85aa2d7416c40e1819a03842a345eb961a17bc5c685ea8223044408a40d185060342301c5ef1619179e2f38b0c8be317c458645ff80022412076c0ed15fd12d625a8b0a8bfb1d2457f45f98e8e2bfa2fbc74b15fd17d6141871282f71eb40bd40b3815e02ca2f6c0030d7917a64a08b048bc724fc58244ff8502054a149c29309fd178614887bc8bbf09fc03f40f181e22bfa074c0e915fd03ae0758afe81df03bc57f43b987722c121c1c0050705065614881948bbb0a542ec4073800601ca2edc2810f290cbe003832e87bb0f7458345d7926e2c122eac9391609174e14c8ae28ba324f458245cf95322c322e6ca9d161917260048ae68b8f2a5458645b5953e2c322d9ca9b161916b654b8b0c821f043c58045a78bd22c322d1c7651601168613f86d08b3f1da4580459d8ec22c0219fc0090c9d0cd644683ca85db0cfc19a8ccb199a330c660829b0b3a0cd4665829b1982330c6668775195e32cc64e8c8505d9167657f8123195a32cc64e8c8505d90cd619a859d0b3e0cd464282ed193e321c19984df059a0cc415a84fd065a30745978c1e8b3f0cd464c8c9d190a0bb22cecc97193a3214176459b843a166618282dc8b2b350c40e8d448227044c580459395fe0484075458b948a2f3c51e44fd89fa30c2219c4331ecd16262198f64866b0cd465c42cd859a317226fc4df18d5161e1c38b068b0b24ec58245819e8617047a2457f84a62d4c12b457d8b7a16dc58b457b9cbe0fc473045799b2a224c6cb455f9d6226cc75945599b2a22646cb453f861209e229ec6a1102514e6415821504f6001413c45359ba20c446e7452f9b4636546cb8b6e8a4f26fc58c4525815e02ac43e452386d615aa1d1c3a30be5148620484b48a3f12d45bf4519960e0e1a288c34f0c0e150a287c9af13562c62286c34b0ae2151a285caff01e22cb407645019536255a257c6fb076d12064928691127111f63e487cd04e50c4618888ef160108e617482d4846f08e411b827087c70f8c586446d960a063c0cd893686731f6c3ee827285ff16fc25742bf84fa1a1215cc7d70fa209ca15bc46d1d39045e58083231686045a150c48108fa2c5a14ece5f08023982005c2a10a020a7415b82eb19e60afc0058c850572323419c829b1941002e19c829b05fe329465d800b19a914060d38d1c854334bc69685010542347a280c2eb19de0d6c1b98341834e346a175c3410a020cd465d82eb05fe329a280ccd1066a32dc6568caf199e330c5a58cc0866b0bac6518c8505db0a7c64442eb853e0ae4647429f866a140428582eb05da13f414f450b859a317a280c4df18d913f627e8b01185e1a9c61644fd985a015461744fb9bba001c6ef44f99c2e001470c44f7960e2c2c1cc8e2687cb3b8c1f28ee489e73ce422e8f3a886710cc7b185fd1ec110ce2198b0c866f3e0c14c8f8486033e2c0048f8c85ff0ae4649830109be0bfc63842b9866e13cc16682b889e7137c63742cd98b20b3457f809518b513b6705836d1c11138e6ca82af1b2d137e63380af18d1136e6608cc30f161e1c13d44d9811601fa26bc68f127113565868ab110722a72269c9d113962c62266c7170d1a1a12264c95d0db21b42262c7150e2e09ca261ca51148507a640681e9033a09ea25fc97f17a6261a25ec217162d07a640481e9101912ee052827889733ac475989c6896f08540e744b3961a2a545e98a9c864b106419244b1947e2efc52340cb88de032c23a44af86d61582214c4291615128e3b7827a893f1d3c57f449b82c207fc0eb4221844201fa23fc5710ae609e2235c94912a609ea234c985179a261a233c07d0162159a232c2d505ba2dc445d428b851609e2231c09301d111864e189c904f509461288b3904a911762d98a5b160911660b183c088af15cc0b1854688ab15cc0b1854888a70dac583445186c615c4224c56b16aa1592223c2910ae6058c106819480ab0154583443b8f1a1e3c58c443580f609e2219cf611ec62ad2218c89b112a2c62217cf690c3a3daa216c8111756203a215c92313ee28fa213cd491abd0a3e6ca828f1b2d1096487827a822b045458044218f5621f21e8cac107a1104e7a682951e9d10465b482d4881b3ac42428eb28817045c580440784f6101648789888807239c475832282232c045a08110815f02bc37e8b0087df3a0c74c43ed9dde0a4c77843e79eda0f9a1f5cb01061604421ebc3d71eed0f9e1eb8f7487cb13cc58343e38be22d9c2f343e185ae2d9416943df8e2a1b420bec5c702f90f6e40b881087b33c842ba8f2283b7078c0ed8007102e23f21ebcf71052e3dca1e6c963079909661e5887d04b20f465628b18879f212c4248272835b06b413943cd92c2) (ReplayFast.packedGroup 6 0x7ec408475582ce093a3a8c5fb0be51d3e3a488868bff27dc2ff474d96f6159a3a5cd95113e365a230ceb108c23aca3a4c1bb036626123a3c1e3037e26123a2c1670a9107ce44181f310f91d0e52c8a3e866b1ea419a45ff920e17fa3a0c2fd061e1b4239fc60d0ade159239bc351080d1cd61cb839304e11cce117823104e11cc617e82d68e5f089411382708e570ba40cc82d68e53350c4118d448daf3c541ec86631e323c9c36b47279dae275476c47239bf20d446fd46d18ade1b4238ac4c713aa0e82389cac70df612bc0f988828e1b062c40846e78cba19b432f8ecf0cc20ddc37346ff91161bfa2f3cb0d0e1a184c2f34711921e17a411f89888e1f2ea42f1470d84522c32385c27b080b270c2024709807209e2374c6e90dca03a209accc3198204d409d82788e0f176c139470586d21122380c70116011c0e13987970bb51c06185810e8dff224458c41e99d523af20cec19d031a204a040c0810bbd05ae673816b19c9052e0a58147031a07a237ec18f030e167211bcb0b07220e3411b40f581ea2c5a378c47d147d1bae3d6887c8dcf198c78186d70dbb3c3478c8f268daf0fb41bd83d70b120d041f383728da315b458b46cf831a066c2ce46cd911e09ea365c30d162d1b261cb8393046d1b1e58584b517011b166b98d888d8729642c246c194b21afe2c28bcb0ba11af644788828d771a4413946b98dae1682169c2d316b60b6235bc68b057d088e3d4888d110907de11181f71109101e2ea81910bd10e861d0839b0dc6101a35ac6950ede127a359c39b04f6243c4c346b195fe274c34c8aff0dca23442fe46af8fb208e2171c2e305f20b62349c8c50d251ab65808305021d1aae1398685057d1aa64fb82f706720afa352c56108de1eb405783ca84970db44d2846e848b09141258a408d2f2304349c7c1117504fe0e98b4f03b104f609f813d162d1a3634782be8d0b1f4c3e782728d071a4415f45a38a0e141413844638066118a28bc9fb0a2e2c32110c41d044107160db81c50b451a0657f86e10eda0e9233fc7cb117519f637586208cf72ac42d645118dce2bfa231caff05e6118a1a7c1670b620d3c2888b950a81145657f82f3010e03a2289c5150a2609c233cc5b102ce19de0e78b5903a119d60ff820304f108860558087044119ce179815b03a119c638f85a08cdf27cc4fa827286a30d4448a8b048cdb3af475f840d1d4a3a1c74843f192920fc4582466b8ade18342b546418c3605d42b0463d84f211fc0b685668c633a34753462f9d1a3a82316ce651cf50cc61988e4e8c5738e472744fb9c72395227bc4fb09ed188e6cd8dae8a73366c6da45358866361227ecd6f1b0913e66b78d8a86bb0d746af41a7834e34ea27acd231a7513b60d38d3486eb348c69a435386a614d47334353866213e4728433189da0cc41a983751c0113b62768e3a866313cc19886311b8d13ce26f862f1b61137e250862d1b391286219862b1b0d10ce21984fd1ae110ce1ae84f31ac10d761a4835d1a950d260d383491a6d069e19d81a71a490e16007800d070901fe13f8089046201fa1efc823041a14e218ec9630dae09fc42086f707bd0a66469829913a2298c55d8ae286370c7418d437d89ea1282159c623056502e631180b88437190410d429f853e18f2166c29f19660b3426f8cc886770a7c19d837d1969104e209843287db0fb421946699e3e3cb2333cf1d1e59199678f8f2a8cc73c7479546619e0a3c4232fced306f119767578ec28cb73ab476146599d5e3b0232bcead1d8119567418e9a8ca7396c73846519cba39ca327c3711c890c866dd83208c9b36f4190464b9b26369a324cd911b4d191e6c98da88c8b359c6bd46439ad235f2005c00b1aad18fe0058d548c7b32cc19d429f8c7a0a7c645463d990e327a180cf7b06010dce7bc830086b73dec7bf43419ef23dfa175c2eb1a7d0cb61758d3c80170bac0058d4085db0cb469342eb8c7a0d041b9835b05da0bac678463d865a34aa31cc32d1a510c067be830087af3dbc1eb44339eba10ca2c4cf590b11104e79b841287db3cd4209437b9e660dea1bccee106f10dde76f837687cb3b741f683e51dd10fb61f68ef48a6b393427cc4ed1c6d0dc6703837086df38141b743599c060d6227bcdff06a513b61ba84f709f237f42768e0c89f313e470d44f789ee38a2190cdcd06410cf66e5833c8667372419944fb9b8a0cc21bac63106ea13ec6e185351ba513ee27d8de08c6336b4317cd990c5b360c315cd6d09fb3574279cd4706bb34cc1a4c1a71a410cee66382cc834f137c0d3835d069233a4662833a834f069c68a44df99620df66438c9a856b307c15a4337983a0ad2180c37d06020cdc7c4430186023e421bec37d09be0cdc7c344df86023e3a209c4131e9613cc7a0441388263d521bdc37b1e9213cc79f437b88263d4a1bcc37907ca3bb21bcc3ed1df10dde1bb83e51dd50dde1f68ef686e30dc41bb84ed1c290dde27c8e2286e313dc718436f86de0dc42768e1286e313e4710436f89ee38ba1acc35906de13b4708436f89f2387a1acc4f71c590d4e1a9835909da383a1acc4f91c390d4e27b8e2a86430c841a985351bb50d4e27d8de8867b0dec19e85351bb10cf627d8de686670de419985351bad0cce27d8de486630ddc19885351ba90cc627d8de2865b0cb41b882ed19da))) (q (ReplayFast.packedGroup 6 0xcdc02184df1b690dbe391836e8c9f1c8c327432d866e0cb2176c33705d9069e0218337034d0bae19b82ea8663010c19b8723066114d619b80430a69128619b804309410d4e02183370e460d4c73d44ed80860cdc27644f3866e010c279485b80860cdc26f8dae86bb0cdc021835c86930cdc021834886770cdc021833a85370cdc021829a88670cdc02184331b15191600586448c87002c32143ed856a0fb2209c2b508250dee15a837a8cc3160433043778c520dda1bcc6291daa0de242cc5811e0121562c08f0290a71c6c38e827290a3276c2e9484f95fe047401c80f0909b1c6c38e82f6906f05d427f45918b221174520482f84e20c941b4846e8ff7230c3fd481d83a200c40eb48178b221174520480584e61fcc483898090031c5c3eb868c8ffb2c042788113064602a402782708ff723943ea88ba81df03bc59580ec8feb260c5e589848fe7256c4ae82728fd700fc17986788fcf36541568d96892312242488b1687230e341c882708fcb2c344238ac70b8d148658584c70a411f8e17385ee8fbf067c11c451f8a3e2c2a3baccc30eea33023e7c8e510251f2657f80eb167203ba344c69d0d120afa3b4c6070ed11f1e7258b071cda39bc3e1c57b1ca61f067198e3c8f7b39a4735857b1c6618aa3ddc3d70b120f9c3d847b990fe2f0c43e47b791c6211414f47b594b21bc23a8c63709650eb61d684b28e4f0b9c31b85ee8d37139c204846e8c7f2944523400b866e18fc00582071a61002e196800a8b033bec28b8efc866f33940b48ce6856b1604583404380860ad43a88aff0d360cda021cb05066e010c15a46298c521c9c58247b393b22bfa3d8cf8106011ebe185872a8f4f017402d80ec8f4b15842b2810b0da108ee5828691090208ec2c247a38b2a347a2e1c16703a116ee3d48823102106c62e185bb148106be0d781b1147d118e57f84630e5d1e6e661812319811e661b584e708f11c463888b048b3b062c0c9859c8f2f2c3456385b28f2b2b1c30e84788d7b1bbc35e46b58d6a2bfa3c9cbaf131115a60fa81ef0ad11bae52886ea8f232c142f185e90d3611740e8460f8dea183a3c7c30b07c11de62c2823b0ba9040613982b90f4a04020c8c19b032217e2040c09f01011dde3bc877716311e3658583948f1320543d48812813b027413c46e79cfe3a5c75486e68e1f1c3c2f4477d87ee09e23b9c0a700fd1dc640a827a8ed70f64793407180e21b1c583476981261d523b3c16f0ae60efa3b1c7ad11090b366ca889d1b2d0a7e37a887c85370a7c14d82cc8ebf010434c80e88ebb0e441c6872e8ea30cdc02082b48e8b39a438ace3d1ca51c0e6a1882f1a89179e0cc817e893b03b401780e8840f350c1038d44885f3ac424a8eb282ff09e433a80d3807204fa038cb0b00e22c1c06982e702fd0b8e30d836b08de2e4423d417f8c360b8c26784c105b20c1c36880dd02ea088439a416b84fa09c2080c2f70e0503762b28b790ad1034e585822f04621cd2038cb0b0bce2c1c08082e700e22c2c11282270e6901c62f782d505b21abc5598aaf05ce182c03880b509ce132c58289d50e2a133c260836b01ba15c42b785730da2185c26084cf016a15f426380d30ac211bc23c86a500ea05ec02f889f113a05fa06ec36b072a182c3758a4108a6170430e80dd0acd04065838b0b0bce0404001816b085e1abc24e85b30c261d4239bc89f04f51c560018167049e1cdc386c08d08fd0d561a88af706a91bae22e874480e315fc12a808700e21cd206ec7ad00ea21f439a80af0c3d034e17384cf09821bac2de83d5078e034c2b285710ae61b4405e80b7054609e405a807301ba15fa151c08d054615fa069cac70f5a034c057887c81a71eb403a84af0e6a045406985de8dd715842b587ad0e8212bc58046c99a8620ac6a2449d80062b1c273836b0c3a11bc23c806108fe159422987ad0e1a2022217c2e70bdd05ae2f38b0b09ce1b242d98ac706d61874237847900ae018439a847f00ee1592080cb071616132c58289d50982131c2f3875f05ce17bc16a816b0b8210bc2658b050982131c0808223111a2b1c273836b0eb9040638a84e706d60df423784790ac215ac352806100ea02140bd810101c6223c0bf442f885e1bac5858ac709ce0dac30e85610d4a01d444e849d0e691bae2d986130ea110be2178ac709ce0dac30e846f08f215842b586a500c201d4042817b0202038c3a3817e885f16cc3b484e706d6184c23786eb0ac105ae3af8b0b0996131c58282e70bde1abc16a8dbf160e1c9c7438e330bce39dc725876b1a6216046bf8723190a3bec6ad8ec7161636ac5638e9d09ce0dac217861d08de11e41ca80af00c23cbc5208a5114b23c1c68f87610ea205ac0cf82ed1eae0cb439a8d39001602a46a98b01195a359432181fb08c21d8c6b18d791b1a191c190864f0ca60fbc32b865f0cc21b5c7868f0306ee3b3c75e8ea91d2a3a047368e571c820dbc19e8db71b4636942bc87668ed716cc30987508dd702bc375449d810e15fa1bec61d0c2616ca0bfc17f04f60df44e1849c8ed30e6c4c4890f04f61bcc3a388828ecf36243b2cd6b1ae51d8e1768d391a9a353c6a18d4506ea06e42ec8337053d07ee3d4881103f6221a3b0ce5f053a0f1c23f856a8ebf2c1c585839707261cba3aec61d0d491cde2a4854508ba1cda3adc7a9110a) (q (ReplayFast.packedGroup 6 0x5742a14a058dca2802391c17502a50cce391833289bf1c8c26f433d8e460cf2326c7230c990c86391832086631c8c19843538e460d4a501c60702ce15045ca854294032acc4c049ff8b461baa4fecbc50b690f06138815d078118a631482788783168c23f83c093f71f54472880c842b00e410a821293eb2c0447ec0ad11f91b763918d7906ca363419087650db9018623c806108dd27ce309861d0b9927c65868ab312ae173a4f7ce590f8d1c0658080530e01022e0b382e50e5e022c12749eb8e3227a646188ba8f3f27c43cf49e782ca15cc2a447b19d223aac32e84f70cc60fb41eb87b107ce16241bd8f271e32234c4908ebd0cda27962af8e9c8ecb368c29785790ec9278e5808053022d277e2178461000611fa4eecb0d108e2b142d945f38bf6184c20d82290be5276e303824e93b311744fe85170a85275e3518706939f07ec5d9875a9063350c4188d44939b0a3c6cf49c59cbe398414e877c8f3b001413d4697907a1a5a337c08d01e50a36042856a8287049c0a187bf0f3a1eac3374287851a0a1c58b40a18142102a4e0ca4d14ca29224dec83f108209ca3b6ce5f08d639822f0c7a1111a20542f0468195fe1db45d28680937702b4275846e9373243c4dd89868e47370417a8dbe85d71c8c17589b71a710bae1758d50936f350c6a28b611a611dfe73b89651ce91c1e38e868c8cdf19bc383477b8ef61dfc13d49b587ee2c1a4d6c09305e6093c4d4cb630499269e02082f303b1268e18883e111c51c8626784c1162d1c7e38f872104e524561028201162d094e36c85a081a3245412980d0933f2c042758308933b0bfc2df836b13232e542b1498f9d7a2484469498d9a3e13d46a68d4f040e34c41ba497985d2104620882d686570cac582497596161cd24b9cb0b070d25c6172872f05a925be15c88088cff238c38c867e8d4f3ae475d855f1d3a18ba02ac6a700aa2c024b2c41f1615258e17382d48edb2bfc370876d093d257e12a8b3f04ad255630589508de336541548d968c972abc4a845a7961a17ec2d3464794a61bc21b2c64b0c8e36546cb8d8d16de35fa008c011002e0c941b284e708dd254658685ad178e16d242ac71f0e420bda0d5c15f035519866568c85053514fe72f8e610af62544582437996020c9427580cb0a7d00c62a381d703a200c423f435986f21982199c33306b10cb61968d508e470bac6a9437190aa3c3a1b7c36f0e460dc4723495386de390a47ac36f1c810dde7688376904b118441488250a4d17062e08b068a5b14a429688f4929f0b9c39782d88ff71c643fd492b93a624aa308ca670c211d36583836b0b8215822b4cb0b070d07d60f781f50e9a15a22ffc9230bfd25262738b068d5f1f54357424b8c3a092a41dc83b0db619c2240c48116090ea657f84c7075120064928800928708c420e86148d7f1afc58244f5866e13d24a0c40909ce0dac23b493f88121e6249ec01f00320eaa49dc311060a1ee249cca590ef1244e4898a510ba924de55985b2926b2b1c2d94933907a16b2495c6e5125524b65578b0c9257244c55e898a8d27238442386929253244c58249219d9e0dda1d9cb0d13f20eca48fc2f70b8d24765868957156620e43cb479f8f3e176a400c6a310011a1e34382be89ef13dc330491b9216243458b491986920d7421382071a61102e5808113166a102a129c05b00be094a42cceb907cb216476583e487d72c0402983ea922b019c03682528ee320643b8491191c622ea421c845108609ca092c021003e330c6608135024a2bfc3ba8b00921b397c4848e609217398472f83fb160d0ffe1fd83ff162d24261ff8b068b4f2c342d38b8b0c0524160ec8b3103ad240e091878715fd2406379889f1103220c5dc888091ff15cc0b880dc91fb2c04182811291f7067c0d1827081df03bc57f439987322c1a47cc6d1026604e423f48f781b209e247ac47f00cb093c032825491e735fc2bc8d891b3d1b5e57f8c990dad1b763278db70ca60cf41f7836f0cae390427b8e570cc239b43318e8107da3a541eb8ea90f623af41f38ecf0b120ddc1bd88550db91846478861085170a2414548ef902a1ea440848ed9b2a365c2ac88a1163114be6d2852f1afe3622475c5850ef2067413d48dd859a1d2c13d421385d2074a107c20f04262c5a46bc0a90bbd234e42a8f0c886b075c40e8434919f0d3413c48cd91c621f22fec0490221144646186e50bf9025604a85109173000c2478278916f0e0408b48b580920452459c1730ac122c64e1827a915f057c12748ad82b622ae179824e87fb0ff458b48a78052045a452c049160108d608f832e835b0c8c02e810e830b061411a81ac91472c0408981110142012423f44179616131c20b86c6913727543e489d291272c0408d80a30225018e074806301d521ee6a18d45041a085413c487989e221de056846e89471db42514875849e023c129486d8f5a1592435c11f02422c5a0abc15710d305b427f486781c609e234bc8e50d2d219678a866307da0f5c78c8f2706f616241f387b090c715c4430c34b0a81217e034806304991e4e0b38037806e1b9e0d181d08daf0a6c19d879b1959197e58585868c530a4413d45818f26260a15ac2b50c5216047378e811cd21b9a31cc2b50dad13de314865e87cb18a41f24337866e18e226fc72309ed0d6639183588087) (ReplayFast.packedGroup 6 0x2dc5998a9896731b4447c8b3789821a9a59ac427123217646a14b3380720762598c80112ab27dc1e7860f05ed18fe4aa863e9573170428b8ab915f5285617b884f8572162a2aec54f142a182c2a240fb82ce0b9458785c101f62ca416d845d05fa290452387d705ee09fc1388a8d02aa156c2ae855300c211e42a282a10c16180458b848b090e1fd413c80950db2213a597c5510a9e2cb62b988669653059c2a3881d15f2115c2a88866964f16c401b4391960a2bfc01f84cb07212c966db833c858f2c0427588fb058e1074054899f10cd2c8e24884709643068c0cf8a228a2b059c57c8a03161a2bec544870d12a22bdc17b86d913090e4628a83908daf1b5c1ba48f780c2011447b4b1f9a9a2a0258eca4117ae28f258dc6c911b92c262d881670a8e154c2a885430c0a115c3c9838d0e5e2be417282db103a2414584810b10ce02dc26e80f4962b139c5834b13992e2bfc68f842712321ca426d4b11833e1c8a511c32514452c3e5838b0b160a0e1a584c38d16070c9457ec72f15192bee28b854d12a2182c2a04af98aaa153c51b464b961a27b4325442388462b9a57bc0a3092a11c20adc15b106d2bd61ef8d4495e739a45434af1961a2acc42085ac95df02341264aed85221dea376c3cf09651886376862095d7010401f85d487330e645854ae99d223a921f4ceb11d662a64249848b041d0e0e1f4838295cf02a42374ae59b660ccc71e4ae389d6147a570c4271ae927662c589d9148118fe31f8a4708ba150a56fc21d0c4d2b7621384fc897710241d584ba95b7397c730853f129a2c6256cc5cb1b3e109c3f3887a8c533ac4759842f0c512b5e71f8e528c5327243144ad59cd22a1c74840fb81ce03ec0eb4ad39cbe0fdc73047bd8f7a2a1a1d6c2db04560eb2568ca93000a2372537cd431a8a21ec141882a8b9735d4537431b862e0c6c2e5479385ca1e4a537cd7f11e6362453744bb88f211d41af84ba959f36cc1994acd803e008c378887b1b3e2b2e2138d751b112b2604185de90cf11e40308866957f01341274abd992e2bfc5808cad0eea14d2209c37b082504be0978b169577181458b47458e8a2a1a55cc45d148d13ce27984de8b0b1a542c2470d82ce00c2353c7c915fe00e438680ee8b133a4c75286a70b123ae22cdc2e70b351bde13986f710750cc619883530c5a2ade2bd8e328e9f223c3a74ab58c5618b2499cb0d156624ca557cbb910192aa617b84b2954f2a942d9467f908e19fa551c84915431eac2ed4a9b908a2a6a54fc86b022d2a566988a94953b08ac42382e505a91d167258b07160a38d42bd87448f3f1f443d5879e95371be41294a9589da2a5254cc42f04f22a5e758848f1d652a5621387a312311ef67258b071c7e394c3de45c993c2172245cceb11d6610bc45c84608c1f1b6430746878d3e1a1a415c823105609ea549cd95055a365a343c3390d0e09ca546c15b09fd064e20d83e2831306240c9880c894708f425148ef8b7623bc0eb4a8b850609ea0cac17103292a260b387b0900b274c4024a39907e21044024a2b82d2075a398c2e10e6116262068e8687cf16241f347b18c162abc2a1477f947228aa36bcc850dad190e32187b08dbb1dfc32186dc923328e4642891890cb190c43242b58efe190c15a46398c8618e2316c77f0c59010e6428a39008519563bf865487df1dfc1f741a7990a069a198cc8514720cc229acc85147214d2250cc8514721282276cc8509d913ce6428a3909e5216e6428a3910b50d766428a3906b90a6e642829a884f28e4213443394723214219464594721912005ca390016359c6be43d78c860f5a1f3c64307cd2a1e3bf8e7e950728e46b24a819472358a53ec77f1d01027e04f80830bbd29ee30585fb0b5929e64728a758d4625ba366c88d0d9929ce0ae84fe8f77059c2fd854281eb151c07a80ff8a8603fc2a3435394721dfc6428e4b06a5104e32184130f7529c61478d7e94df36846b584fc94db0a9458b4a6b8d3a1ada29cc5390665297601f8a5c94d3117451f4a5f961a2ac44994a5d82ba296e2d881d094af057c4ed4a4f94a227b451f40b181c602c413c415582da055427f4a4b960a16c41dc4a4982ce276a521c613108e2c32321cf690c3a3daa297ca391aca190a1d2cd8f0a5d0e261d28ba70711066e582846d03362f3c2f142ad855a0aa413c45a78452169a51dc90f12fd28e66ac822b1ab50fc672f83f11cc128de2a58b530a8d28d6145857e946727545824a1f960a274c50f4a318c6e16d2517c8d31e31103e31184de80ff02ac207807e945b11dc5a384789457321443d812512311e0e18282d28f03330c66087830f022c621a4cc85160232b43ba83488677321419d86d6939b35d46c489cc945323d472b497f93a61b944bf4a27924624941394a2384e202ac237433b86760a6c3ba8cae943f1a3c2f14a1d812a024c4c148b38c6e258a289c51306d622ca50cc7db0bb514361a5850d16a6152a373c0330dcd18a624789c30c5100b601c802d039d28561be83ce812f09e41a6809690ef186c43b48cf919e0eac50a827890f30dac30d8878942f120c0518608942b11fc1c14a138666367c6d94a1180c228421d7c2e5075d284623f886c941f01a413c49fd93fa171a506c21d05b5282e0b185730a81218617281670c4e20740eb8065013211fc43082789413)))) (q (q (ReplayFast.packedGroup 6 0xcf2540cd4f150128e65718b0a93af2f1451c4101937a04024e6c38716151f4e1c38b0a82b7087c0ad413b95fe00e409d80f0875f140c1d7479f8fa6275a241c4830c36102427380a506d611ea1c4c8350f3d066e1c48afe831f063c0cd45ff92b617fa058c06d0161172e4e685ca919b0ce45138a4082272c0443581128bfb2c0408e85fc8d6f1a7c35b468799863304343813490b71bec466409b81362b2226fc85b09bd2cd64708b33906622ea199cd9f0a71010e02183328a23144457f45d78bc62f3c2eb4b2d8c16152a506c2e5141923c610e87828eab17ec3aa43d387a60f5408745c991e21722595c9b1130d2ca621384f8964313f453784268247048c08b4b138dd21fd2354c8550faa27e451382f7148209f4351845d04e21aa40ae804103a12c3e17482d10062057439a41d583ae2cac0ea4b0989ce0b8a543ce6b150d2c0e58682f712652bde23f80dc95db145c28189328b3323ec2cc4a5d85d2067c52e4ae79c7a03fa566c5791b3d2ae630d836b09ce0e4c5114a9f961a25544a848f791ee11e246ac38716150ee6174839900e2290418883b890a3295446a885094b70ba40cc845102fd0ee63ec82d681f303e41dc431b817a0c6a4ecc4eb020a11ba4ddc6a10b3d263e23f854a931b01b42384949998604ac66046dd884e1b746a248ef998633045768134884713c4211454b8a962d3c2a2483b90d6100a371c6e313921fd2417c6f5107504be660812d025d094e1298272902f09cc0c0896e8eff18dc2d68ab316191dee14889c48e1b1b3444246dd9a3e2cd22f9c5f309bd1a1e002877a8c4b29bc198462391f60b52189c0ad0626043a028c05101d10b8617082dc8be72b7431145ed992e347c5898427000a1dfa2cec59d0bd9154658080ad09d6186c583836b0022288c1cb43af8c6e17ca07fce5315e503ee18283ae804b00942df8b06804b2c3c07d80ff131a2c2c01285510c4a107420c88fa8c4b2bfc17985c10a9a059c36e87610e0a0e6440b85470aae2c1a2a8c0fb01fe26345878b0b004a153436e855115fe1704312845d14820e62312c41905e6059c2a386e70aa62c0a2a8caff05e615342e08399148211744a48b288a2b0bf40fdc72f05b9009607d88e1161e03fc2e0898d0b162c2c2a681670dba009442389d3109a2cc445d85f31602232445f84eb0a2a067c0d18325124e29044ec8817149a182c303854715f216cc2a88b2f0cc220bc1e887951376000c0578625137e07ec21285808a2b2c3c07d80ff0b8226342c589f913ee2c2c4708b31160213ac2a6802502ce1b742f9884d05ca274c4c78409073229044ec845d0c16151c57c870d11de15441418af70a2a160408686870849263e27585c11652249c22e8a40931b1f5407d476182ce16bc30285428e0b18042b785448dbb170428b87d50b1507e62e5828f1b3d009658780fb01fe2c2c2a681670b821f542c583991482276422e860505a2059c28b85470aa6154457c81f90a2e059c59882e505920b3c580870d03a22a342758061035a009419241f9859e2bfc0b382f303a200cc2a98a8d03f1169e54f8b008a9b17044f687d50b1503fe586850301fe064c5854369806609c207fcb0d0c6e2c2a07dc5c1161e03ec2d387d90dba153458585f31eae059c7838399102e280c2a1854701fe2be474386050aa22c1c0cf8dab0e6a0e4c113836905a5155e57f81670b7a139c5978039039e083c01d8b368a9b155c2aa85c1161e03ec2d387d903461b742d1822705a6140c7ab85050a9a059c7838dab0732205c50185411d0e18143008369160d19862758ae686d3042c1888b0b033e068c1928ec7044e12ac0b383d9033234c417285b709ce1e64363846f1642147c07280af015201341e38d7f1c662c5c3308e4b1cbe02d41b4833504ad12ae586850309551b765288a410731169e2d38b068cbb3ac4759863f8916124c58b45c588120a8430445a781f62c2c17282d5044e089439a455d904604fa297c03f14b512ae2d38b0c83272c34309819286370c6c2e243699e2a3a7468f82ed05d62a0c2978f2f131a0dd45408d7906ca363419087650c9e36dc329833d07de23d472b8e6d056a29f47298e951c7a3aa4199865d1b6613dc56688651172263a07dcb0f0b822c2c31b86330c962c340b38399157218fc07d87d90346067c2c883250a8e2be42a881f916622c04275846f01521cd458341f9864a2bfc08384a909561a9c59781eb826e23e207dcb0b095a03ec1728b0b03d613ac31b864b02ce0e6455c85c1165211743eb8a4081f72c2c2568b0b0c6e192c0b3839915722c342e08b0f0c7e0bdc0f5827f0c66041c5838b0b09d603ec585839681f71cd41c9822501f507ae58586370c96059c1cc8ab9161a1704587863f0c66041c1728b0111ce2cc457f81f90d461f5c520845d0a8e075c0f5880d04222ce20fccb0b095a2c2c31b8b0d0b822c3c325816707322ae431f82f704fe27dc2ae8b0116622bfc17286dd03f207ac16d81d9044a00e4019827106d21c142558b2c8dbb2c1c58586370c96059c1cc8ab91e5e2c3c7638f571e0e0f6458685c10c7e3c545848e330cc22c0459889f70aba0bdc13f8aff131a2a0408382e51b563a7468f82ed05d62a0c297836b09ce018423787350ec20894546815502b6392c16d85531afe02cc2a280b90c0e0c6474383170dba) (q (ReplayFast.packedGroup 6 0x2c1c1fd8129052518b6058859708ba1704316884b1092289c52087d9153918b60588b531616165c32585b11c6636ac6bf8d1f05da0bac48e8d6b1aee36346988d390986325c19d837515021d9459288f51ae636240fc8acf1c7a27bc005836507ae3964328865502ce3c1c1728f57158e3cbc763855f0b66182c2a585730aa62c1c7258e530c5a2c1c11382250e6918b603289c515e62b2432c84f70c72234c4908ebd1d563a44743808b0726231439a4591938a18b2261cdab016211742cb85c1098603d4585810701622d4c2cb864b0b6238cc68f82ed05d6002c48e8d6b1aee0d941eb81670e0a0f643b08f0705ca35fc6c68f57158e3cbc7638d311a721d442808f151662152c65785710ae60a6c56c8375164a2a0447a8d731b1207e45678e3d13de39643288655160e392c7298591044e089439a459181fe1da45798e871592190a261c0b10b82130c115884b10922a743578a270b21130e58580b116a6192c48e89d302ce0b9456385c10b66182c2a58b070986089c112873489871abc3b482d3049e189c2968311012a240400189cf0d6503d64258849144e291a058c0b10a0602c4325816715f502c60588b0d0b561eea058c0b10b561eea058cb0b01622bfc2618b5315121e5c4238dab1afe347c17682eb123a35ac6bb8d8d1a6234e40588c9906760dd45408765164a35cc6c481f9159e254c005836506de2c2c57f82e51092212c1158f57158e165c7978ec70b82157c07a8f0708ae1d845018a3707b23a1c2b78b071c9616f472b86510f8e0fbc541865909ee219446989211d7a3aac74880ff15e6394c71e8e33070d130e5828391007e067c33940ff938a0a8c48d40f593da130c51886ae81632d4c48e8a890f2e211c68f82ed05d6002c6b58d7706ca35fc6c68dab1eae165c7978ec70abe34c469c80b1192e0cec1ba8a811ae61d946c48b2503f20dbc567895301ea2d4c5448b0b0b2e03fc563879713da28c4424884b0b82130c3ec8a9c81ff2c141c38b0681eb3c1c50183d91d0e03d474383d90f2e211c6d58d7f1a3e0bb4175891d1ad635dc6c68d311a72325c19d837515021d945928d731b1207e4567895300160d941b78f57158e3cbc763855f0b6a2cc45a78e3f13de3964541865107de196427b886511a6248475e8eab093e3a4207acb051c6a38f44f78e59150619441f7865909ee219446989211d7a3aac7488b071c9615ec07f40b1961620a45a98b0b123a2a243cb822b108e192c07a8a370ae22b1c2da845716622c041c08b0709de02c4162832307a902c651b855305ca054c16d80b081eb1f7c07a82d290532c141c38b068987289c26140f585ca2c1c058c167146e1d840858b810e6a0f1c043857f016a23e407a84c1052603cc01c80b08a1f0e6c414850e96b3059c018815316ab026c1384603961a140c2fd82290a96153c3014a47948e29043eb82f68b870bcc2e14b538b2e00925a8c2e50e5e0b52166cd1f05da34e419d8375150235fc1758d791b1a1d94005836506ba172c19e836f0ca60fbc78a88f51cae39b415a8a831ca63aa471e865b09ee18e446989211d7a10bc54b88b910f60b3429a8538969f2c04657812a95b3368c3b287e715b12d0e46e8003152528164e98a048dbb1bbc443435b960232b436e430186b60c02284c5090b822d0c22e87d5073229022f5c5030bf608a42f5854a968716ac28187ba9017028c08a464d924238cc40545e391c220cc32645098b5614242d287ba81a72a641f480d2830f061c2f1412f825e330a4d8c5390af116ae2cb85aa91e70db44ca84788b1326c436a87f486070c0c50643778b120dda446c9531cad202e75e88f516963aa23bdc77b0ed919363d4888d11e506960d2864c8d431a84414880a96572ecc4434007800e2c622f6c6e1165504ae6bf8d6b1a62347c64b833b06ea04ac57f443b998610ec660412b8bda13f4095449f9c962c1c71f8ae31ca638cc2bd8af288db2bfc34a846d093d0e3e5a18b0086e72c141c7434186820dca56cc87b163d29e658d8ea893771b644c045ab94fa170456c8a510b5615341cc8a470a2e064c58548f3910e2ecc111482191e62b3a40fc81f10422c620c4cb01031226ea288caff13a61a3c28845ab845229f42e08ad907320b9452882d50fb22902095c40f059a1f9c53c8cc31982136c0958005152503e658285ab01f12d3614d83749697395c58dce6d15052b665a58b0683f307e456c8d9f084e001458d4b4b960a2c2c1c34b49807e132c0744b47960a0e1a09eccc3027a33025a2ce3315c52d0e0548114953734c468f8af315c60fc45698a9a968335ac6b984f903f12cfe7558ebc967b011c23f4b3b89820a4a59bc03900e52bd66a182111a892b8e27d8a871c9618aa54dca6f0942103a26fcd6b0942103c53884de85e30bc43684a8d8e362a6a536cd951b2e138c53645eb8a9e17aa53ec637161529e668f840f09be1d2c334caf51a85056e0cf815a88270dc478c83d91e4e19a420949b98d422032462c8fb1519144e009800f0a2522ce0a0810d14f1022e00a800d011519fe462867e8c9b08a44594145939626e20a1c1451092050a0d5c507044a06aa1b7c64d06dd0c86190836e8c9f193432743d78642193a1adc3d706b50d061eb83408cab29f432a4ac994fa3a5a541ca7d1d290cb61968a8285d70bac541433d9b72) (ReplayFast.packedGroup 6 0x2b4c14e8a93081d0e8655983a08a2305cc1924509961a211c49a44df93a2137a270cb0d107a24da26fcaab0ba5130e153824c86ff0dfc37b42ab8e1e2c12153c2ab054e09e222bc5830bb910a6090829287c704e403943e18c26144a050cb01023602821dcc16f0ae603721d4cb050d32296451385d48747367c19e4373913a1e74156435b8a2e28f21a9c8f516950c6e4548a3c859b2bfc34a876f0bed0b1e57f871d0a210af601f84cb01d50ad637d8882816302c42df8b06846f006c00c801d02fd085673686548423325c57f8b01195a2af43ba81f9881e15e426f41d389be14d42bc840e817f0b9405f41ad9252175205fc16703ad02c605f80b10c6e2c2a058cb070fa602c20d2c74b01eb1f9c33440b181ea02c405f84290c26140c1f1413d9616130427084b481eb2c142e080b112ba256c05f8a91109e16e458340bf961602fc5838386817f2c345828b0701ea2c1405f8b0d160e16e42a685c1016225744ad884f0a2e285409388cd08ba115c49283d91e0e255c4b28b0b1e5e16f42db8b791c9638cc74e8ec71eae34c436383c71cbe04f458380b1161a2c2c58285b912ba17044ad80bf142a0e4c2a6884f0a2e049c466845d08ae09f44ab884711c225945bc8e4b1c661a140d286a3030222ec17a81670a8e2be43978553058e2d620d2cb0d161616e44ae85c112b628541e38e5f07aa0e4c4b286c7109e145c492854d07b23c1c4ab88e109ce3cbc2de85b716f21a1474e8ec71eae34c44b787070f5a2bfc64c873f082e0ba426784c10f3621ac743857d059a0bf46578119015223ec354413d960232b4459879f0f5a2bfc64c873f082e133c743813d0599064e4e282830ed903d605f80b112ba256c34285b90b82285409388cd08ba213c28b854d12ae259458584e716f20b4416482bd01ea2494400870702ce01540d6803081eb2bfc0d28633057a0b2416885b9124a049c2a684e70b7a16dc5bc85c101ea20040b38893006103d60c986a313f61c7c45982bf0f5a010439f81d310d6084407a80ea832718cc16484e711262c3c05481930cc1069658086a313f622cc10a8af91421064e306811282531304368410b86ea0a6c19d80fd995e03e64008c98817f170405880bf03f210a40948aff160a00fc1748b0b046e18dc5a384cb06e60b4c28f80f901d6042c07e831a825307e40948637161504a60fc8503017e2bfc58580b103f217040d28129032507e61d18b0703f215a471941f981622c344ae895b160e16e415c80bf15fe2c2c4b2895705d2170415a8633142a162c492851713da290422e81f8856b36ac68f82ed1a6234e405f8c9906760dd45408d7f05d635e46c68765164a23d4005836506de392c72b865101622c344ae895b160e16e415c8f2f16f22bfc58589571d3a3b1c4b28f570b820f1c20b8399072e397c7438a4107de294478383d9075215542d18f150cc20ad41ad835287532c1c2dc8b0d0b8202c44ae895b057202fc57f895712ca0e645208a5108ba2c2c36384cf05d207e21d1cb050ad22c1a1a9ce530b962b920fcca370ade155a05fc0bf16162c1c582838681cf29e475e40bf81621704073859702522c2c31b80bf0c0504d618882d2825325744ad8a91109d02fe0738597161602c42e080bf0c6e140c0c940bf92ba256c15c80be820f270c51d40e781622c2c2e0859701ce041c586851712ba256c15c858a820f2c142c340e79616039c5828b07070d039e0588b0d1616165c4ae895b0572039c4ab89650b822854400892516022904275845d160e2de41728af902ce01843308031033e1cd207ac4c10af9039e0588b0d1616256c4ae85c101ce18ec15c8b1d0731039e0588b0d1616256c4b2895d0b82165c15c80bf160a2c5428f40bf94a229041cc40b181622c342d58b0b0bd62c32058c0b10a1202c42d5850314fa2c2c11485fb05ca152c16a854f0346067c1d140b181622d4c2cb8129017e145c563845d0b8212cc4258849144e291a05fc0b108ba165c2e080f5017e1f545208398817f02c45a98b0b0b2e192c2d88e331afe347c17682eb123a35ac6bb8d8d1a6234e40738c9906760dd454087651ae636240fc833d11ea36ac5678e3d13de002c1b2864f1cb2194432a8aff02ce0f643b08f0705ca3d5c563845d1e5e3b1c2af85b30c16152c2b88573026a0d4c08380bf1d0e2a0c32c84f710ca234c4908ebd1d563a4457183a9044e089458387348753093c31380650a5a0254480887b000600e426f8caf195a239c389838111361aca1a9caff0b820d4c57f82e5034600cc1f0813f021602dc59c435386a608943ef435395fe0c941dc4129816216c458240f5909621245138a46817f2bfc04983a9049a02fc47c40e796a62b1c058845d0b2e170407388470faa2a342e38a41124a0bda073cb531616165c058864b08ba039c79785c11b56130c316810701ea16c47198d7f1a3e0bb4175891d1ad635dc6c68d311a72325c19d837515021d9459288f51ae636240fc8acf1c7a27bc005836507ae3964328865513a6059c38283d90ec23c1c1728f57158e1174763855f0b661d442808b310a962c046578b4f0ae215cc0978ae31592196427b886511a6248475e8eab1d223a4c2758e8712fa04a4719816705ca0b041128b071c960e4c3fe862b10be1642094c24f00ca14b4225844510f60d4c1cc8a6d0bd2))) (q (q (ReplayFast.packedGroup 6 0x1dc43d087ec96631fcc3bf4b2b90aa2442189c4eb0625280658383868dd31ba45004a8d86ca2a3234bc8550d2d0c865928320951b2a341904b1d85360cda519c387161505de0bb899c87d335fc2bc8a6884130fa4104820b0cb910864708420878b0b941e244a1875e2c2a0a9c17302a507e625081f88b2f17042cb8a408a17142c51980ec917b1d0c58245d78bae2c12456c093115906fe292861e836706cc0df888286bf0d7c06784709067008400c82e70516023410e857e81432c0418280a0874f106c1d34831906622f441846c3960a289c361479784561e5a2e7c61d0c26173a4edc09313b52a1e1928b548f232c0405684f1081601ac3c848a7805e229a315ca871c9618aa19fc5bd067d0d161a28542895f239c3d584ae962b28fc1cc451395fe021c289460f9096183a399c1710ae61592391c7330e4609c2587cac7079e171a57dc7ab07692be675889bf1d652b9e586895709c124e658289d312712b967258b070ca2194c55b88f48f730e641c387b916092b8e3de8e9095b3085c2484ad3823a012408c491392262c12566c11d105700e407948139056204a55ec72f0c3d0ad656382b4955b09c413f808705ee29ec2a943bb83320eea553cac1154d19be08d866e9543033c0124a9588ee11cc057861d10f92a46698859514d92a363b28b248b37166c6bf462385ca188a545cb0b09a21b1a170cb010ae215cc1c084eb022e224c59e416185fa0b82047c161011e095221cca9509f910de21c8437049d163e1cc845d0b1e12c2544c7ad11c2202253ec8670ad529e61b08571101519463288e4b1cad0dd619d837494e314ac29b81d481930324067847894db34e458f4581895a0b520acc50702b10c1e4c4832b0b010be617c8307162d04a6267812891fb2c0427588fc90e72034439880e92732c1434c893887c316fc1f04a699b1a368a531c94915a117863d485e094c3350c6a28827105a2c62418c8d911751c0e418870294871b943a947b7908e173213bca4313e5075e30e87ad04ee1eda04cc41b083e192a047c08f0132075a52fc04907b9163628b858d14d1294e3058064915322a42c54a4f944e01e2522cb071c9627143294a399c66064c5734a2b82ce207225dc4e7097521a658383868a5f059c297438b93a60e2a0acc15910d1216e423885a93f7019404e483782be20da109c2790cea00e4109470985e6126c3848212874f184c1d341b7910a06dc43e464792ba256c4fd89ed0732191a508c173077d2826397896293f71e3458349ef95fe1ac446886e5176a15ba0d6c69103591c0e3818a8b10f51c9e11487269223211c48849d5834625e24e3c31111c20b5a4d9ca0904e126c622c87d293530bdc5864047808e045a0fdc2e503f5260e2ed83b5145516064c18581012a03a24cfc8fb0471179611585e493170b9c39782da8bcb17942e344d5961a27b426a493786d613c423d47d384f211fc3e947698f5a05dc43e46038c36288a212c9890c0610920ffc2f30ed1058e0b181ff03a924d658687f3126523161b586408f230dac46246ab96160c9451c46858bf608a431345018bf61404586458584e61a8c355432d865a350c17582ed1a3e2d7c6a245158b0a2c1206dc0db00850b7e16f851485570aac3c8435d86ba1a1214ec29d160d11b62368b048ff720f43fd4707821a1c1a365c3950d950af615e8afe92532c342e68bd50b59227e595888489bf298c26f4373913e0dca428caad10a123e64ac8a8c83d707ac75848c7803a006443d401f8046007c43d48c58c3611c2459c04101d102762a4809d03ad22ae1c983970e660e4c39a88fb0e45031e52c87c5148101e64f687b8804f031c013807890cb2c04056899e906b27b452f45dd8bba2c32414c5c11489202e2b58b570acd1a0e19c8273144e1c7c34147d3869a152a3e3c1670c0e26a452441eb9d6626ca04ec81d013904c647c81eb026211fa1dbc84906220c143d583b68e0f249419c8706812f173426a860b012d161613d846b0b0916ae58385bf00a616aa3ddc4e71615104e7ab84128e871f2c3a147b994a212c2146c28d0ac116462c882788f671f9c43d43e59d760f923cecb010236202a10dc8e30f71086610d821885df0bbc12a40858ac215ac04288668b572df41ee431f8b56251418f447580d6017423a477d906a2a823b2cd731b1e1d923b7c6e513a6262a195c9d506551d861928876832b11fc13c828b03291c3e22e8a5903ad1c0658380a90e691bde273836b00c11b2e1cc8387149e2c12261c60109851aa624886088d2b27cc330468586760cdc69c8b1f1aea10cc56680428c87294c51f4639960213bc380462d812a02243fa4603836606ec3fa4007937e18fc4e380068bef274c64c40db894226c206bc0d701b607422f5c0870aa517a65808caf0f3613b2268c4d10f65177642385c68bab08ec13d45d3844e1f8a29cc5a30891109e3198635162d104e78a841280870cec19b8d39163e0dd42138b411ad612840218a710a71172e37886868b571bfc4a3831e835b2c1453081ac8b2311fc1b0856a8adf2bfc4e986990bf1155e0b285730a89154e0b388aa8a9f29b41f983fc8a9b10043be42a982ca0aa412640d1811a0342296c8e31665144e57f82f31691138e1f7865687fb36546cb84e315260a941fc83fc89bf231c26f449f85f61b2a14ecaf3093e) (ReplayFast.packedGroup 6 0x1f2c580805309e20c2c08780a30152011c23f8b0b0ad22c1452c8b150a2e27f41df40e3909a22f2031c0631186038c426816281c72c1c0318b0b01c61fec5808639015210242738a1700a60fac1b585bf07261f5458a87b907ba11741cb803d0781038e03180e3118621340b140e395662c1c0318b0b09ce0dac2df883d06362a0c4f9879500c20664071883d11c627ac3ed87dd031a0e1c58240e39602014c18580e306d605cc58086610e69038e0fe856301c619d20b1c7d51669018e5838aff16160b840b18aff05d206641cb836b0b7e20f45598313083e081428b89f913ee215417b866b0ece060419c8925057e0bfc0eb80410c2e04fc1008062840b20f41cb8ab3083e0c4c1748199046e139c1b585bf150627cc3ca86f708de267423f87ad02de186422485390bce16b402b80d912b60f7419c839903c207bc2c6813f05ba260c02086791661080610282010e4119e638f82be85c32c0431c830b01520b820ebc76705d2066411b88e308fe296c1df861d03ae19e453582728d3b00cc07540e78326039a30cc5030c3119e63b382e9033208dc23f85e7077e00143d6870c883f107c192837d02e62672170c3970b7e0b842d183bf02e61cd2296c6610b450f8655e82708773362427a818315c10c6e20d841f12a10c4e4ae882e83630e8c514418195fe0ba4582803f0cf1058e0c087fb02c5063655986e50fe620bc402416382c606345008b0a831b2c141cc88071735058e0b18177160d058e0cc87d5030206c4582816310aa201c2c54163961620f40c08aff0faa0ba40c689650732058c4ae88e30626145c54282f704fa1a7458385bf063600142b886cd0ec60efa18dcb0702fe0e4c0d5872f01021cd2189c7d5030214b41cc880706350bfe37b8a5a83631fac57f418d83322c2c576883d15660df40d8845115fe0ba40c6817f0dee2c1a0d8c41d160e27f417f418183021f545808b0b09d6015441e831303620c2c58041b1821e02bc1cc8807147a2a143ff416382c611742c681b10ecd060641e83b910062c044618b0b03021f5445d871b07c22c0a5d4cd97113a36525d3c023004227120a3c14702921db25d2c14f02a21db25d1c019003627121dccaff16162c0418582e1107a2acc576837d08920dac583418d87722c1a0c3c18d030d13ee7198b4509f62b22211c1250ef50f86583842307c11b7644786dc8307007c34341818306060445d47ff8ffe2cf24acc6db12b21fd25d0ce5317390c4e1898b00836f06dc13d4b2996522e22315c62b1d212d6669c8b58973f2c141c34b9d95e62b221d0c95707412e6e3e58a5914812e3e4e28af287e32c1c57987bd07e22e3a5ccc3b90b212e5e44687c293c738f44f14b9395c22ca20bbc61b02ed2e4614889c4971f136c0e94b8d872a22f2309c84d0e850f861f08b068be3184c28185f087c30f8439a49e396662dc2091c6991602274c358812313c516ae583836b09e216aa5bfc5c10b722dfa2d2c45d0b4a12c25b2cd31167213b45b24b8b96721762541c4a1096517666988cad15fe325c3ba84ed0bb11f0e58d87c315052e261478a12970f35ac5af4b858abe3a747524b838756102423d4ad99a86351457a8ad910f52dfe3ea8a3c80e7080c0258072961f0fa46b58764948738f458749e39186290a4d7c055135d1cf6580830b13c517e604a873d0a1506d62fc81b511012dee71f84fa8cf713f456e81250cd1115e33d8b0c8137089c04d420b8416115a2eccae11a8a350c5808cad0bb22d923b6c76d160a15ec58349c5938a2c1a4b0cb0d12c21f925bccb6f0ca92dd62b98b7495230cec5488d1e96eb05c42b14b73870e2c2a59ccd3116712dc65418b6f9c96394a5b6cb8107b917f658084ef0bf928ae1728a2a96d72c0402783288d1f1a3c40249bb92ba26ea5b4c1f9156918b61ca8b0a85c70b8c3164b67964a28a25b2cae10f4613d255dcb07002e005439a4a818c022aea023cb01023a011a45ec399070e22f219dc33b163e2a044db837487c719d41f1827896c72b741994b61881e21ec56e4b5f9652284c5678b5d851e2d025adcb01195a1dd42764b59840e2c7a5abc0ab0e692d561038adc96a706641814b4b960e0e1a4d6c60713592d2633a8487091a24524d7c053101106b60d68b048847184c1b584228a1f26bc40f850e968f2c94572432780a60c9a5a0cd7f15b92cf6470887c87070d2c1c1429b85362c7c54089b716992ce658e8d3915022a4468f8b4c951b13d457085951a3d19163228a8c8643246454a836507d20c820d3cb1d034d2a0e7378a82959339bc56446559cde19524a9ce6d159119464a986509667254c72c48f591ea1942587c8f51cb10cf66d0833c959f36845674afb9b1a3692196c32d1aed2a9e1968d7880170cb400542eb85d635da54ac2eb1af12466175800a89f3246427c44fd923213f227ac9191ae90cee19d84f4866f0cec19b429b853613d24c1c83f13051e860a687a0951328b454a42138332084a4fecb0702e61cd2391cb0f1619161647d872286bb1c7c2c240db86ba036a3dfc7bf15f51ee61ca87b88f2f08a43cb4837954e2c3241ac17315110e2e1c58b04843f087c41b4197906a2c320a9c19702a5165e1cc8596908b27f458647ed883a235a307c95d0c1d19c637a88450ce1179628b85e48e0f05043834433960232bc3cd84328f43)) (q (ReplayFast.packedGroup 6 0xa140b8837887cb18c430c892107ca157c32c885908250f9674e82050c5e13dc1f283719e120dc2209c4f708251d8e3b182fe8d572c2c1c686ab033e2d4233bc3d91d8e3c1c74885770abe1f72181c3d90c62186449083af0cee157c18146779d3a081431784f707ca19da01bc0370e5e21823b1c4ed14261cae0fe8a628d9f2c0418288648cf70ebc344466d828e11821bbc2bf06ee1b3a2bbcec716160f6478383af0f9903d669880f489cb0bdc391448d992e2bfc2468adc899b0e8c3f384cc883f0ccc3a58448829f35ac64b82371ae6362457f84e5029a053c3a5841e89cb35ac11b8d731b1234c41ba86690cf6139220fc4db083d139606d8a63066513361d1833d0e9619a456e448d8e5213f433d814f09b503d610880f5081d11266b58d31066603d406d43f78e96103a1f5c4db09d90dc633683710ec50d8e17f836316521e8c25c43b1961610240c041e383c622021b1cb8905fd0c0e32c885909ee19da17fcd7f1b12284c0d28b5e846f0cdc54841cd86c609e20e5cb0d158e072a028cb0d158e27c2023c04700a2066418141cb92ae16ca028cb0709ca2474028899d02de05cc1b585bf008e0ba4585839709ce0c94030846f0396145c335854508a2112401c856d05fe0734267849f0e5612a20e6cb0b0d8e18cc31a87350262013407941cb960e139448e8051133a05cc5858397064a011c2b48b0506d6139c237806108f20e540b78b0d15660ba40cc895112ba256c0e585a300ae08e416d863303be018c2f3848d090e15dc24f41cb89ca2c34559895100a224745838b0b09ce0dac4ce8173072e0c94030856902de1eb42df883905d206642a28a5b07621eba031ca5908fa2c52028c1ab00a22c1c2728b0d156620e41be8b0b13e627e43f9827d01020e4a028cb0709ca2c34559883906fa2c2c2b485bf13e6145c3b389f906d60ba40cc87af08fe018c58384e506d616fc5868839156627cc28b8b0b0ece0df40cc82e913f215a43d78051008e2c1c272891d0c1a185c58688390c3a2c2c2df8ab313e6145c3b383eb06fa15a44fc87f306d60ba40cc881f046e0eac23f89410ace02bc473876880a33a1c272891d160e16fc5868839156627cc28b8767138a011c30686170c3a2c2c1f589f906fa15a45828e33072a3cbc76384d51e0e27dc1ec836b1d3a3c546d58a9908fe09e42b388bd09ca2c344ae8b05144e139c3f98965008e0ba40cc8a5908fa1a4435f83f716da01540f78735099a1cac16d84a900ae014423b81cb039a033c2a348bd9a3e27ac1768321152a0fa459288f507de195c27b866307da0c041f3837b1e4e28bc49081e91636392c51447af92ba2c1451387f3046e012c52c869116da153435f43eb96020fac45e830b0f5e014c31985a7122a15de2d4857693d7347c14d833b195e3264400860f05ed260e300842692330c7440082f68e4f3a74206872691a72c3456383cd10891a2678a8f0707b21a223edc4150fb5230613e89430b45190e4f68642917b2c041c0873c912f0e5c19246679e5e199a40fcb0514b225ac4b684808ccb394c32c8af309ee1992040c72f04e20c9404046658cc63a441f68b3f0cc90d8e1b188ce8c232b0c308480795c61e82401ca59144e12c2390cb1b0e411f3671e8205057e1c323b9ccaf098a3262393c6570f990f8e5148e9d0f8638f41028e5309ee199c517892103d20f8c15f46fd83d2199618089210cc91b3e1ac87728b3b0f9c18044e5808e1c9c58542958cba0a5429344999e5e0dea0c7c6371615061e36786fd030e063c2ce43eb9602139409083ea892f125c24c8b168f9b13dc3e642ff84f2012c17f45038a2e140c3f247ff881a1e2e32c8b3f06b21e2a3b9c6630ee51d8e1f687628fbb196459f870c8ed7081c53646799d4a051c56a41a7840e069a333c6670cf119de78483710c921dac1f686768ccb28bc33247db9d221e823e6c1e90f151f2e1f383408f4317c475284f70bb21e2e33189210ee70fb451787638602199679386648e43195c0f4870d89ee2484344c663145e19e61f68f270cef0d04332c37b07cd0dc61b886648cdb0dc478d465b91a61992324c8d31e3518667558ebe8be33aa432d45d99d523afa2eac9190c91002e005864886cb24641b245ad80160d921f6cf5707d90f9e7ab83e68b4302542d045ab95362c1a1e0c7cd078114ce0078afc8a1f26ac287443182a21e820c0c181161509ae2f88b0c84bb09ac12e894d112e10c423544f997162c0227ac5d91601082e2d4820a89730fe427c421f8a0e087a20acb97160d0fe619d84f485e310543b94047808e12e448e40738a5214cc23f8131007201cc33b83f905e1163649c8c988a8b16fc5cc44b9875e2c2a0d3c1a7163d108e1f78658835b134426581ac883f13f419940479616011c1ca8b0687e30d442a2432781520c9a1f1c42f171d0f065828a590d121752189c1470c510afe74e82be85ff0fe41f142e19c7a080215fc66d04023aa2102ce9d0cb6195c754840d1d0e278a100cb6f1591063625c8af9031907f6661878b1981075e6bf87bd15e60fc40e9814d0845063640f8824830313ac25a4047808e2c3458586370955048e057869a808f2c1c0bb804681c71fcc01240638a0e2842023c063160e011c33f8b0b1602014c18580e3024616ac58240478f9623040238b2b161622f2023caff0b7e) (ReplayFast.packedGroup 6 0xb9422483411d0e170478a84150fba3a441b5861b16ea0e1c7198e3d1ca62bcc5d38ba3138a28d404188aa83f30cdc6b582eb046e19143b28b2515ca392c2af83d91d8e2c2c7838d731a62347c0b382e508920d8c743841507de3c543ee8e910f7a07e4273843f003e1ca451c451f92ae087456388f1108e177447c850105ee189c383880104ce015435644eb992e0cdc6b582eb046e1d945838f2f028e147c2ca83651c6a193c5828aff158e35cc69889570aee36ac2758b2516be23d471e8745166608041d883031d0e3c5433b45778d2621342ee451f960a059c1728b0b09ce10fa23acc9708ea2bfa1b8c65910b213dc1b844eb91e2106a25dcd6b192e2bfc579829d174a10e426d812517210f9674883e488930b9410e81670f8e10dc22586c6887f2c2c1c6851f164e107e20e85848837325c5ad8afe868b089c39785a306890f8e1b58a170a9a297c467434f9d4a04ac748431395f2211c47087d50c1629ec1be85b313ba145c1e8818d14ca20443d489df10d90c0e303834e84d70f6478a8f070c0e17ec74387da828f051c58685fb1616106c135428f9ad610bc54b87e716c1051e7638b0b1c963a747978f07160e35ac64b82371ae60cdc175876515fe051c3ba83131b5619145928ae507b20ebc1478d7f1b120c0c5098acf17521d2c21c876d195a11241c28e871c661f9c1f78a291e2a1c82181cf2f15fe051c3ba8313051e2c1c64b83371ad60bac11b8dab0c8a1d945928ae51c9622341d88d7f16160ebc1ec8ec71d3a3c1c181841f087232b422483851d0e38cc20a8e3d040a3c54729870d07c62bcc0f482910cd9107e5858e4b053a394c71e8e33070d0c0e4468f2f12e638cc78a857685ff35ac11b8d731a62347c1ba82fe82570a742758af281eb347c6bf812b01e90a3e1898dab15fe051c3ba8f2f160e35ac64b82371ae634c410e828f0b2a107c5838c97066e35ac1758237062636ac3228765164a2b94725888d07623cbc57f81470eea0a3c10e861b16160ebc1ec836b02ce0b94181895f04ce1a6a181c8e716163b1c7258e9d1e5e3c1c743860f082a17c427b83031d221d1440082f7068217045ba8f1507c638cc1c343418f8a031c5138aa30f561f8440843039e5e3a9430c89210d110a3e10e828f16160ebc1ec836b066e35ac17582371b5619143b28b2515ca139c7638e4b1d3a3c1c6b98d311a3e059c172878306ea1e4c6568b051c660d8c5148e3d0762394c10285ab09ee0afc10089210cb60fb41a083e706f63c9c3248f09087e3a1c7488ea5060621647588eb3085e2a5c4e4887b0ef62da221fc607011622aa20fcb5f09da1e0c65643b1842a2de42bd87c086272bfc0a38775160e35ac64b82371ae60cdc175876506ca0c4c656841f07b22c1c1b58313195a2bfc0a387190faa1dd458584e71d8e392c74e8f2f1e0e325c19b8d6b05d608dc3b283651a620a3c30d88470cfe24441d78d1f05ea22fc464816709721e4c1d18b051c660dbc5728a291e2a1cac02188c7003e1ca454c84bb03263a1c1d8441f9afe19fc6c484391a3e0cf41b78ae5083e1c643ea8911119222fc4238b0b1e2a1cac719838687630854390431395fe051c38c87d51c962c1c6b58c97046e35cc19b82eb0eca0d9469883b1160e0dac58584e7015a186c43b8011083a0c4a1d8cd7f108e19fc4888d891a3e22fc46483750f5e3c54266864f14522b943958791042a183c72587190faa24443d78a2916160ebc78a88c9117e211c1ec8ec71d3a3cbc78388651002166417b861d15822b144548adb14ca149c32b870d03d22c6c74383b1087e24fa432cb0b160a14623c8cd6b174e2e8c5d28a9314de2d8a395ce4b14522c2c1d78f2f1c7a2de472985770e8a2bcc4008e5f1cc214fc4a683d10b33183c5544313843a16620a3cb071ad6325c11b833705d61d940a38dab0c8a2c94572831307de112474343139e5e051c3958b0b075e0f6464b8d6b160e0cdc17582370eca36ac5928caf16023b1c7258e9d1e0e0e1431884491c6622347438e3d040a10547298f150f9a0f8c3868af300360c4c0f44331956a2e9c5d18ba514de2a4c43283308e572c2c3c88b06828f2c2c5838aff028e1a4c4268b8c828f2c1c5808b0b0f220ebc78a8c97066e35ac17582370eca0d946578d7f0c5e0dbc5728e4b1e5e34c468f814f111a1ebc71e8b791ca61cac2bb874515e62e9c5d18147174a29bc56884f310cb330c660812512061dea3c8cb010d9e0c145b5861b01961e44283817515ed1cae7838e9d1c96223471f87bd040217c415f83591d8e248479786888d57284c4f141718b6205c2224c6071616022c4ba8393044a188a1c2c3850d55053e6b58caf1afe34c464b8d1f06ea1cac58082371ae6362457f8333029e1d2c0fe84488fcf2ea437888b88f5f38cc4e64793871a2c9c3b1c5850026180a246c8010bfe09ca0a7cd6b1a3e34c464b8375091a08dc6b98d8906661f9c0a7472b95ba1e8c24646319ad6325c11b8d731afe3624698876315fd18be6b58c97046e35cc6c4833705d61d9457f83a3067a1cac21c459985ca1662275cba7174a2c8223acb01195a1dd421c441387462d7419e43f7864a11ba1bcce9d057e17c438642859406113452440f587ee03d20b8c225044e0e343c9827081972c04182821d0c3613ac4fa86cf015a0c9423a80cb0516))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c04884f107520f64783860707260c0c045840911f638cc50b8e3d1ca63b1c08782e1040236ac57982cf138a056439a410f960e32bc5808d7f0c5e053c64b83371ad60bac11b876506ca0dbc3288e4b111a0ec47978f150e4d03ee3ec87d501f502465838b011616020c0488957060a18dc1d48ac702d6182c2808a310a12212c43788710a2e27dc50682b902b6068c087416b96020c1410e84ef05ca059c56f806504d209941338309051611fc1b085650ac6145c28185c10b161f641d6410f96020c1430d88fd015a1b3c1948325126e26bc035847f08a502464ab8aff13a62b1c5838b01161613bc041863705ca059c04881bd1b561f5416482cf11f2211c47087e5109a14044fc82f7049e09545138707012a240435b80550d6605ac08741bd9c9632bc5808d7f0c5e051c0a780911d0e10545838c97066e35ac17582370eca0d941b78651111a0ec41d48083161618dc78a855f1e5e0f647838b4f0f7a3a44763878a82d702bc0f94091828e053c6578b011afe18bc725888d12ae020c585863705ca059c583860707260c0c0458e331c7a394c04882e1040236ac57982cf108e23843f28ba71746257c156816a81232bfc58380830752051c5858b01158e255c1c98607011623ec0488ec708ba0c0c7198caf1afe18bc0a78c97066e35ac17582370eca0d941b786511c9622341d886371e2a274c79783d91e0e1ffc0ca8dab11f214243f2897d05ee0e6426b41959c96053c6bf8d1f195e2c045838d6b192e2d3c1a083311d25024617280910bca0a120a3c083028e2c3431b8b0a828f2c045838b0b07d60c1420f8b0716020fac0a38aff07522c2c041863716020c1447e86cf16d602b430d83050f8a29642158167158e0edc2bb8517141a056c0de81c3064a24dc035819508fe10da20fc87916d6106420f4437819e28da1f5c08315fe0ea458586371c9632bc58083d91e0e35fc31784371d3a3b1c2248b0701060ea457f8b0b0c6e10dc7638c97066e35ac17582370eca0d946578b011afe18bc1b78ae509de3c547258f2f07b23c1c18184091c66285c51483eb0e4e0b846d58693109a2e32224ce87089610543188dab08920e62225cc97066e35ac17582370eca0d946578b011afe18bc1b78ae507de3c5457f8b0b1e5e1e84748844b1b5611241cc444b9afe32bc5808631068238cc28c42e1995e2c046bf862f1c9628a431882e087d735ac64b82371ae636245838d3115fe08541d88ba50ef61e440a683ea886f325c19b8d6b05d608dc3b28365195e2c046bf862f06de020c1d48ae515fe2c2c31b8f151c963cbc1ec8f07160e157c4ab8ac70aee36ac318888d07623b1c21b8b071602020c1d48aff12ae2c2c31b8a590f8a10ac1db851709de0b940b386990c0e0e4c181808b11f60dac2258a590f8a165a225c399072e1cd435f872f02aa01942a68a5f0fa510de74387c30f163a441a08e330a310ede25889250e450ea6041863b1615024617281670c0e150c1a6809d0752024442f82c1049a017c20542e186820b821d4c16713f5020e041862d160d0e1609784f2868338f47258e530975061e277836b0ec1051e4b2895710f1020e255808281eb289c0634083828e020c1a08b01074e2bfc1c28b0b160e0ea41d78b07192e0cdc6b582eb046e1d941b28d73010635fc6c4834108ea0cf41b78aff028e2b94580838510020e9c1e68955158e17746d58acf1c9622341d8860f1e2a12341398917120e289c4e9855f1d8e1bec4738775195a0f647978f071a62347c07a8e3f0f7a08043ee8e911d263a1c18189a11c66061c55a88dd174e18921d4cb011002183c139890713a62c2c1d48386874f21242574385960e2c144b9434186820ebc585416b8a2e23ec563889f11061eb437c853302d60bda198cd3106610d061a08b0b15fe051c5638b0712ae10dc2bb83a7070a0edc657438586822c1c0a38aff1ad6325c11b80831afe2b1c4ab8577086e3a1c19b82eb1b5619143b28b251c960e147198a2915ca0fbc7978631082a38f472984bb1e2a19da224c6130d2510fe58d87c3174e2e8c5498a12870b2c1c57f8147158e0d044ab857707090e9e1c28b0486830b945858b07086e0d043ea87d905aa089c11287348683051c2af83411e2a325c19b8d6b05d608dc3b283651ae6020c6bf8d891a62347c1ba84cd06de2c2c57f8f2f160e3a1c1d3814712ae157c1a08f15192e0cdc6b582eb046e1d941b28d73010635fc6c48d311a3e0dd4266836f15fe3b1c1ec8ac71e5e3c1c583884711c214242ee884d117623e441b8aab117e0bdc4008e4b15ca32bc0a7888d0f860fbc3ee8e910f7a1ebc71e8e5315e62e9c5d18ba515b62a4c5378a6709e6273c26d43a79b560bfc32883ef074e2d3c1db443785ca059c585860701160e4c1cb87350e5e295c21b844b0d8d0ede400860f0df6274c4ab82e507260e5c39782d90c460edc3f68273091a02544838995130d0e9e76383d91e0e38fc5998b710fba3a441c28b4486832c1c58289cc83f31cbc3114083843a2c2c04185fb074d020e2758aff028e2b1c7978b071ad6325c11b8d73066e0bac3b28d3112ae020c57f84eb028e2c2c58384ef0a3d020e5808cad08361dd44008e4b12aa17746d58645164a2b940fc859516be22341d88b0112ae20044aa8e4b0c1e239c2af83d91d8e2c2c10e8f2f1e0e) (q (ReplayFast.packedGroup 6 0xc2c10f83ad04fa25520f5cb07072a3cbc01b878f03d5087e55d872f012107ce01b8b07161606ac58087010c7107ae01b8b53040e3b1c6d58b07035607ac743860701161cd20f5cf07160e325c19b8d6b00c638cc1eb82eb006e32b457f8b010eea069c3b28b2515ca392c5148d7306922d7c1d88e3d097235fc56e814f0402157c32c84f71d222cfc490867a8387059c0dec2e5033207620cacb07072d05c616686b505ea02543aa416b924a1ed20adcb0512460e2a0a7ce4b159e1c5414e412b9d4a2e8c56a40cb9b2a365c2ac88dd11420c52048c2e50775020e580830b064d00de5858b07006e2c141c3406385d60d9201bcb070106018c01b8b0b0196139c1b580910346067c301839281232bfc04183a90122018c01b8b0701960dac58584e70c6e186c400860f05ee04ac3ea87d1141a1fcc1308a9f0c162b7a095c58b025e09d4132846f02562b7a097c5c113221d32065caff075202440418063006e2c2c31b895705ca059c10e8801158e023c4aa8a9f0bba17fc305836d04aa09a41328261141a1f642c585c10ac62e542b0408f92ae183c2724063961a18dc5854037806e0ea40418aff01222c1c0318d6b192e08dc19b82eb05a236ac3228765164a34c468f83751616032c74383d905760b2c17f86510c6e023c0b387d91e2a35fc4008f2f1e0e35ac1d3812f1d8e0f3400089f7124610ac4a888fb0b16270452a860b0116392c533824f00ca3a1c20a809513a6157c48383ef0f1612fc2f68e91135619a40a787bc811f3a747978e4b111a1f0c763808f1c660e1a065c6070726032a0a7c8ed0be5018e01b87d90752024457f880114b210ac031412f879e1bec1d38ac7079a09cc26285010b42093a01bc0371d3a020c57f8b07075202446bf8d6b192e08dc6b98d89025e34c468f8375066e0bac3b284cd06ca0dbc58586371e5e0f647838e4b15ca053c1d48aff0122200464b83371ad60bac11b876506ca35fc6b98d89025e34c468f8375099a0dbc5728e4b160e020c585803709ce0dac31b82e502ce3cbc1ec8f070c0e0c0c2048e3314523b1c78a815b059e211c1278599088a1e520adcdab05fe043c1d88726829f3a1c1f78ec7070e38cc51481470be2023c27b8dab1002183c17b8f2f0e321f544888f150b16232445f866314ca299c1f685270df904ae305831a811f0bfc19b8d6b05d608dc3b283651afe35cc6c48d311a3e0dd4266836f15ca0fbc7258f07011e3ac4759842f051e27243bd87bd156a0f92087cd6b066e0bac11b87651afe35cc6c48d311a3e0dd42668e4b14520bfc71e8e5302560802047cd6b066e0bac11b87651afe35cc6c48d311a3e0dd42668e4b14520d941b78ae507de0bfc21f8e3d03d2394c490834f06e100de0418aff075202446bf8d6b192e08dc6b98d89025e34c468f8375066e0bac3b284cd06ca0dbc585863705ca059c4008f2f07b23c1c1d38ac7021e3b1c1e6800113ee248c4a887e50b4a171c3058dab145608ac01b82ff00ca023c71986511c7a11fc4e2827903d62ccc5bc8541069a3a1c78a89e31c9619920a3c4150f222c6a097c3a901222bfc40087c514b210ac031c60f05ee018a087c3cf158e1662048c08301222c3431b8b0a8197022c47d4091960e0244087812f0346067c0658b0a825f2c04182821f16162dac0c3410f81062c2c31a86330c6e32bc5808d7f0c5e051c0a78c97066e35ac17582370eca0d941b78651160e02441b58e9d07520b940b38f2f07b23c1c57f8e4b111a0ec44e9810f1e2a056c09786071d0e10542f88ec709ee09ac33187bd07da2d3c1808dab07ce1f5416482d1108e2384426837b11763c9c46488bf145e24840f48eb304120c4c4b48967120a0764387846d114e18a20adc3a91e2a2c1c6578b011afe18bc0a3814f192e0cdc6b582eb046e1d941b2836f0ca2392c44683b101062c2c31b80911d3a347c79783d91e0e0b3c0b88dab1c662d3c1028e3d06820cc41bb412f8752043c78a8517160e32bc5808d7f0c5e051c0a78c97066e35ac17582370eca0d941b786511c9622341d88083161618d4319863701223a7417281671a3e3cbc1ec8f071a62093c12a80651d8e056c1ec8f0706061c9c2268e330aae04ba0adce87082a1e8474887bd169e36ac0ad85a90b6238cc71e8e5315e6397c5d38ba30a9e21ec153838482b70b440ad412f9c7a27145d0410f960e32bc5808d7f0c5e051c0a78c97066e35ac17582370eca0d941b786511c9622341d88083161618d4319863701223a741d48d1f1e5e0f647838d31021e3a1c20a85f11d8e13dc0978ec7028e053c6578b011afe18bc725810f1d0e10545838c97066e35ac17582370eca0d941b78651111a0ec40418b0b0c6e024474e83a91e5e0f6478382d11b563c545a78806825f04bc7638147029e32bc5808d7f0c5e392c0878e87082a2c1c64b83371ad60bac11b876506ca0dbc328888d0762020c585863701223a741d48f2f07b23c1c16781711b5638cc78a81950f4104be0b5860b0c020c6c78a826b0cc61ef41f68b4f060236ac1f3827706f61bdc7938a2f124207a454b87e7041221ec05f84f30b5204ba0b5ce4b0c6a18cc31b8e9d1e5e163c0adc2e502ce01941ec8f0710c202fc0478e330412271471e81e91ca624845798ae906e1043e0a3814f195e2c046bf862f1c9622340418b0b0c6e) (ReplayFast.packedGroup 6 0x2c041828b6b1622061a0ebc4e706d62c4430d839314460e5a0cdc8010dca274c559861b03ae20fc4de89d70fe6241c0cd893e83af186c1b584e70efe259423780ab1155066e242876e83031284028818103ae2c2c02884a1161a066c57f8b0510020dac41c8ab316620c6c4f982810cc21cd20ebcb01195e075c0488b0083af3c1c74e8d311b56325c19b8237152a0fa459281d7161a2c14585839308120dac41c84e715661d440f889f30f2a09f44928661088611042d185a51365075e6d58e331afe325c19b85790baa0f5c47a8b0d10722c1457f8b0b0c7621447978ec71d0e1dfc3a8895b07de3c544ae8ac1158a0f64427824b14ca347c21d8e4b07f2208471e89e31ca61e840eb8e9083e32c2c204883915662cc44f982810cc21cd20cdc0511b56325c19b84a103023c1c656819b094206645868839156627cc4ce81f105ca0b6a0cdcd31046e13e454a8821074a2c947638e331b5635fc64b83370af217541eb88f51c7a2ccc1d8820509ee0f646568b0b0c763cbc78a866307da0c041f3837b1e4e28bc49082bf1c6638f46d58b0513de392c68f81059ca6075a028c051160d02b658084ef06d6186c36780ad16ea2e0a028c4a1161a20e4028810516220dac58584e70336068c301839283370b942084105961604d42508b0d1072095427381811e0e3b1c6d58b0507b20e541b58f2f04d2068c0cf832504d63c5457f84a1161a09a40cf860f16162c1440081a3064a1f641b581351072139c16984b50e6a07ec08289d911ae182430e8095087a2acc40287ab0bb624ec44288570eb21d5c0cd41fb961612841ca8f2f07b236ac64b833704aa08dc54a83e9164a34c40c08f071d8e13d41088821118e007c54c81fa84d72c0465789270d8e2a2c39a88d70152198404a86090c3a10f403382231d0e064468f8f1503f906465828aff11a21a640318939036a06420fece33192e0cdc11b8a9506ca0f5c1f48b2511ea0fbc2bc8d7f1a623a7457f8375024a208471e820513c62ccc386837903d22d1454b8461081e21ec0fe853484d30b9416a425583320b9416a42119e5e38cc64b8337152a0d941eb83e9164a23d46bf8b01160a106c57088211c7a2ccc5bc87cd168a084468f89ee84971efc40142019e2a0f643934181894206045868ac709a906062508b0d03022c14585863b00f2249449189bd07122cc20c0cb0515fe274c1258b0115fe2c2c58384a1161a139c1cb839307320e245588269033e23ec192827f11ae02a40c0809504aa0802134cb0716160e5c1c9897084ab10f43044201960a0802125cb0509422c3457f8b0707122c2c41c84e704aa068c0cf83250c1e092a12ac2e505a9092e4008ab10dca1fcc246892b100a173c24288f283f738cc71e8e4b1ca63a746bf8c97066e15e42ea83d711ea2ccc5bc8657195a2c143e6870d15e6075c0f48ba7174a347c38181fa84531f441e6421f89b2188a100c68f122507ee5808d7f160a13ec10889ef1a3d075e5798ba5192e2bfc0eb8af3174e29ba092cc97046e2bfc5b28ae11986330409287870cd106d657f86df111e06d20c8c19104f507ce46e894511d907ae44e8736838716c4286418f97460a9c48d417182be089427f416f8c7606641ce816e805f00bc09f416f873e25c20adc5a90a86152406a858304f100060008b0716160e1a047c46b0bad00de13988430f56227a000c037160e000402585bf15fe2c2c1b58b6d0732100401a80450386018e58286990d8100060008b0d075e2c2a000c037033200dc0d58b0b011e053c5838063032a0c94172816709ce0ebc5828aff0c1e19fc423815b059e200417b82010b3200044ad85ff04e229ec55f824a82b72bfc0318037160e2c2c0d5808f029e0ebc4238195064a139c5828171160e0dac2df861d0f2a2674030816f0a8a09e428280d902b607ea0b8c8010b31056e0f783dc829f2c1c58087010c71023e01b8b0b00c62c140a78aff0e32255c01b8b0713a6211c2818ac70df6238c280808f05ca059c10e8adf00ca09a42a2408f9106023c0ad89f712c1023e57f88e30df62b1c423871913a6220c0ad8801011d056e114868502e20dca0a7cb0703562c0431c80a90e69018e01b8b07161606ac57f8b0513a616fc0f9816705ca018c1b583af09ce065419281eb032a2c1c1b5860f05ca0e540b38b0513a616fc34c8a5902b611f410f8633029e049c38b892509021a3436187b506a2015428b870507262db439783fb1212063a10fc195160e25c41c941eb83d618d43198255040200044ad8923120e1cbc1388a9f05560b6c30582fb00ca093c0458095009a261c23b8493091e18fc1ff820b04f10806319863503560c9427383af06d60b940b383cf0b3218743ca846f00c22d2423f8545017e14e428d8227157d07ae4b88392831f127c16d414f8c1e0bdc3da839880c707cc57f803716162d4c3078d7f160e0e5479782e5040e1dd464b83371ad6018c7198dab07ae2c141ec8e4b1e0e0bac4ab855f158e3b1c0a781f315fe00dc5828b530d3229640ad81eb031e200404741eb95fe2c1434c8a5902b6274c4d183c5153a023c3898717124a1a041e0414f9a3e0cec6b987651b122c945728a2903d6063c10f8cad069213f45af814f1c7a0ec41008255011e0bdc2cc892304563c543c58e911d0e1694142425595fe2004582421f85ca))) (q (q (ReplayFast.packedGroup 6 0x18741828b0d16162c1c55989510a2e20e44738071083a1cd2182cb01072e0b8e19286610e69029e2db856d077d02865838b0b01420e5c1c9820102a5028658683bb07822c1c585895706fe24cc27083b30c3a0804050839706490286583851711fe0804585839d00060b8c58080a1060a164439a80a707a50dfe585897913aa067c1928b0b160e2c341dd8ab312ae08c2171c9f70faa215435b837e8463139c455823101560b8c30a43c1960e0ec458543bb960e235458243b99c963c545148b1b05750ede41e884d13d10aee27182ba83ef0dac2f0857509ce20e43d4881511ce10b40fb83350b821874057856b072e141c1fb43b189ce14821d4c8ff16ea145c41443a78d2e1d0a1d2cf151e0e0f645178666829b2b1c41c86fb02990e865598839111e1b8c3a4879511010e7e01c8628840b081458083330b360db21ceca8b0741074e580879b195e34c40eb8a1313c6097427b81d306ed0e2e27189e306f713dc0f4837a87130d8c0a4812a870b13dc1bdc92106ed0de63d6812e86ef3c541ec8268847b025439c823c86e320644dc43278de621fa18aca6514ce114c2b68006852b1f147588eb3062a27244e1845310da1dc4216411f8f8a3ac475983151392270c229886d0ee20c9c407881100aa23a4201811f052904ae74e8e8703d21764095862886db2c04657879b0a690826580830509e20e0445140e794523a1c1b18a131596350c00f820901cd0d8e74389e30e2a0d3e74381e90bb219e42304349960a1c3c4d386be83a724840f485d9085e2a5c752887b03a60afa150c8ff0b21060611b8d3109da06020edc0550b4d075e6578b391a6217a40c0c1810f462b2a07bc11501ee045a0a8c6f511ce397c730876d15b6075c36987770bea232c0ed414d82a205340a488e705410d062dc8522853f239c14f433f8d3223aa198c049080504964c381250fe90ca61f98428864f236c1ed43158aea17844ef43138446178430e85750ad50c3659f8b850c31060e276818286131b442b54303995a0a6c1dc8b00830732b45808add03060842117c47f045d0c0656a82a7081d0bee19685ac85eb2a9c2d642e185162a9a169c285154d0b365c982cb97122d0456742a7974e2e8c549428f924207a42ec828f054d0b1e0f482c6857713dc15d42c789ee24841344187830e2c3215fcb7b0c5509ae05883dc84ab09544f2825e84d328bc32d826904d6167215dc1e90cc624841348a2f04d61f2a153cb7b0c563a92150c6cd04f61ea444441a58746069420941859ad6061204fc41d044e027a14ec017033e14ca145c3370ed608da142cb39163a2d62135cf27093109a679783ec84bf19542f8425d87de17c212ac6550cb1094e57083a4847b22cc57f422f8c16281c1f8421f87c62c1a10ac599161906160c28362806f061401b421196aa10e2102c433160232bc3cd83f8840308bc58841fd93c218420fdcb6d160d07c61c68b0483af097c12e4185830a2a320e5c8fb16a106d62be83dc82c7230c4268162834f214c129419b9a86351457a84bc83232c3455988390395063e557880e80032c2c0008586830f25745784185834e08da0a9c36b09ce180a09ac30d0c2e0cfa096cb0d13da191c22b412586a22cb2082cec7124100ee34c88d114b21f14218402f807600ba07bc0af127502b674e840d03d1014618882fd05422a2201bc207170d0006583800116160894113873480032bfc0288001118612845868b0b006e1fec58081630e3a2134583836b156624d418d82770502198439a4037960e2c14250805101ee00040828b0b161a2bfc41e88c30faa1fec47081630e361c7442688d3125225842c5877d10ba17040568036820b2c3441e8aff15661b941638ae712ae24a43fa82f7109a265c35c4001960a03dc2508b0d000201e41cc40f78c5a2c1a041cba7031d014658384a100a200045858b0d13da1ee2028cb07094224740288b0b03ad01467198dab192e0cdc028851709422c340c38083046e2a541f48b25026a2c2c58281051c9628a457f88d10f8a1a6452c84310c6a18cc6bf85790baa0f5c47a8caf16020e547978e9d07b23c544f68f0713f2214476386e513a62acc358856f024a08540c28dab066e08dc54a83e9164a28a46bf85790baa0f5c47a8215072a3cbc2738f070812285c100895315e6394c71e882116ca33044a4816705ca181c0a9812d05b6056c07b85c4830b3a1c58d87a11d222bcc7298e3d10422d9426d8939030a08f2092c83915fe397c730853f0eda25343c283d1036904165828dab030e32bc02884a1161a020c6988d1f192e0dd409288211c6638f419b8237152a0fa45928b331d8e27b47838f1507b22c2c1ca8f2f1afe15e42ea83d711ea2de410284f70cc60fb418083e706f63c9c5178921020a0afa0a9c39309b223ea082ce4b020904d62508b0d030e04d468f8b0110720dac0a982e505a9054e57f8b0513a61b9446887c50d3229642188b0b0346067c19289270e6a064430e8660826b2c2c09a8dab00a21284586818701062c0465783951e5e20e41b583d91e2a27b47838ec705ca0b540d1819f064a0e4c39a821f150e1984743861d044607f2041cb0b02a6020c39a418789422c340288b0515fe200417b860e80a30144583418187f23622028c4a1123a0604585818703022c2c02884a1161a2c1457f819a830f) (ReplayFast.packedGroup 6 0x15842b585910f5a04c402480f683af2c340c3824a83a3207c3f941638f8a2c340b1858b06f20ed20cbcad7057e2adc56a40a78726029a0bccb0d12ae0ecc559831d100224642468273108a08cc4c9876e82c7061c40140a7872e029a07acb25074636ac07a81d682c3200454f414d81d203ac227844d0262152a082c10506ed04f65858b05160e0e1a02dc49508e2017402d80f2827705d419241018af22c2c0088637161a011c6988a13066636ac1b680f582c6326205ec35906ed029e1788584813b138c58d837a8133117452c86e68023128400840579012286c4754011873204ec0238d31161a029c583805706d6178c41c88e1044618745858335015e1a6c273846f12ca24cc0b18c9905c20fa45d48d7f046e1ca405e85e915960e8c005836f11aa38cc47a8ec701322c041cb832502ba0e540a483d90a2e3c1c008841d11f63a1c78a8e9d0faa05e414882e9013a01dc0b082dd061e03d42e084530626392c2b881291a3e28a41c082050f8603ac1cf82ba81eb16ec3878a40817b2c340538b07008e04ec02b836b0bc620e447082230c3a2c2c19a80af09ce11bc4b2893313ee004420e88fb07661f540bc87a905d207dc37a8101144e1a8c1ae87cf00821572053c0f516022c1c58580a712ca1b1c09e8393099e0534009819f0a0e02f20a6cb0b160e029c4b2839301ea2c041cb873501522af2053cb0716162c3402b839506d6139c29088d501ea2c041cb813b123a2acc41c82e9008e0df41718017033e1f7c283815d00ee0b5c4e380a70ac2037419a8575015e17840cb847081eb2c340bc80570276247441c8b0b160e139c174804711ce088c19a836b072a187405786f502460044237847112ca107447d899f05ae23540a682810a0e057403b80a7025e158406e80f5032f0a440128aa10a5629c41aa881d104602dc10c8356829b107439a41239072239c0a68223066a18740914179960e2354582413b96162c1c30d836b040205e409d84e712ca2d5c237413b96162c1c586813b04020e745598231094905e65868b0b160e0ec402b813b02f2080441e8ab312ae2b9c494899913ee2564080827d064a08c20bccb0b160e0ba44ea8411033e05e41c9815282f32c345858b0712ae27541748411033e0c9409d8ab3046104ee5858b07160a0e1a02bc057073102f61b582e9133e0b5c3988077061e0c12050c92f05d22c2c265803f12621ba202bcb0d160e2c2c0238d31077602846bf85791072002c48e8e9d09ce05e44b280570faa2384763841711aa1e343638a8b1d0e38cc03c84cf09820e5c1c98ab312ba256c78383d9017a2c04657879b05a60fa4327813b16162c1c0bc80bd160225941c9839701522af209dc7350b4623ec14087f3032e185c306827702c6052c64c81d7074623d416f813a832f2c041b5896505d211bc1e280af0f5a01dc59e82dd150a1d04229884e8277246c1dc40bd87762c3402b817912ca2c1c48e80a10f1a2c2c4ad895d07260dac27382e9074e02f448e8b0b160e2c341dd80a102f2015c46a8e33008e34c42bc8d7f00161fec64c82e107d2193c4b2878d074e347c1ba82370faa20e4470807907b23c1c20b895d15661b1c26084cf1d0e2a2c7638e9d0c3a185c30682770d7a066c17b814b0eda2b2c1d188f5077102f623780bd123a2c2c5838b0d077602840bc805711aa38cc0238d310af235fc00587fb19320b841f4864f12ca1e341d38d1f06ea01e47838f15082e25747438ec7107223841b584e705d211bc37b8661015e013418183a311ea065c25985250a2e0bdc42a886d0d46167c09d847e817b02bc39a88fb050205741ae804103a211742d28a47150a04bc3d6821a80af2c2c58383970726015c0cf897080af05e45858b0712ca0e4c1cb873506fe011c58683bb014205e45838417123a23544b2878d151601e4783883912b6257415c83d911ce34c42bc8d7f001636ac71983d715663a1c7638e9d00ae18744f986bd05ee1db44008c9905c20fa459288f502960ee202bcf15008e2c2c1748b0d077602840bc8b07082e247446a89650f1a01e4783883906d6239c69885791afe002c6d58e3307ae1b1c26084cf1d0e3b1c273846f0dee198402b8cad05b20b4c1f48b2511ea065c25985250a2e1eb443687a50ac211fc05e80b7078e0f5459b437f960202a455e43058e7e029c58b414b9d6611844b384070d16286c0a585d6832f2c344ad895d05720f645428ac50962213c52a812f0f5a0f020bccb0b160e24742738e9d008e34c405085791afe002c586883907760ba476388d50a4238cc7438ab3106e16cc30e8ac506d60dfc3ea88e1032e24cc1d983b71e0e145c64c839507b20b841f4864f060a067c0ae83a113ee011c47087d5156620e41d3871f105e0d7441882f7008205e409f81d108ba291c532812f09a61eb438886dd10250e865808caf0f3606041d188f5013a05b445c819307710c16583836b0c3a2c2c2738521073a134418289f70faa2acc38f882f05ee09f435b832507421c2c3ca409d82ba067c3ea82e914e604bc2b285610586031c5208571004a224c22e853101390f16580819f06d629cc2b28561058615cc2b883d5116d0f064738b0d10721b743b68e9d1c9628a458d82bb08c2209429e439d8d8e225a1bfc37f001e005c0cf897086ff2c1c48e8b0d16162acc1b588390b66)) (q (ReplayFast.packedGroup 6 0x18dc09e803b161a2acc1748b0709ce0dac30d8585054200cc02d8b12814f1e9c304806700d603ba052c0471a6215e46bf800b11ce2c2c0088637161a20e402b808513f227dc74e813d0c7601e4783803b1d0e2acc0038d1f05da2c1c1b5847f0ad60efc30e837d0f5a15a414f82230d7a22143f98e331d8e0ae43b686691122222c3518a6d00fe20247258aa714ca299c5148a6909a62c6c327814b03d223d404bc92109c602f2042c011161618dc5868ab3160e139c1b5831b107227cc04240898c361ccc53e405780222c2c31b891c80a32c2c0088637123900ee00382e916162c1c1b5813d002218dc31a86330c76131c1cc80510072015c2e080a50a2e00ec05881910882113449f80f30ab604dc09c830480af014401c8b071616131c27382e906d6015c2838735011203cc015803d07b9015e0288039003604f458580110c6e2c3431d84c7160e139c204839900f22acc174836b0c6a18cc0a688390322015c30e87950ad6111409880f280af15a425985b313f225b43f98801143e087c5804051827a2c2c0088637161a18ec58384e708120e6403c8ab3000e0dac02885c100ae014409e8b0b002218dc586863b160e10241cc8079012e145c2aa85a5023e04b43cc409780a2170409e8b0b002218dc586863b098e2c1c1cc80791566001c174803b016220e40c88b770882250449f89f306fa27dc4ae8a15148e200422e87a71361015e5808397014e02c441c819116ee110450b80f5127e26c41be845d12ba291a028cb0b002218dc5868b0708122acc1b5805716020e5c41c819100a2145c34a85a280a304f458580110c6e2c3431d8b0709ce10241cc807900ae2c040c88a1708fe20e41c9836b0c6a18cc33583bf0f5a01441d58279039a2a241fa83c91075015e09e8b0b002218dc586863b160e139c204839900f20dac02b85170b4a20e4541812d0f29015e09e8b0b002218dc58684c7160e102455982e91072064402b86f7127a27cc1be894113f21fcc40087a680af011c5858b07027a004431b8b0d0c76131c2738409073201e407b88e710720dac0918ab305d218d4319847f012e15ac1df89f90c3a0df43d685690d7a25ac3f987d70d46200402b8041029904b6221844114160eaa08fcb0b002218dc48e40f78c36120c15040f58aaa14b2052c039098e0ba42d2858b0fb200bc40e80f302ba022439a40a180f605b41b4813e812f2c342d2809708b20eac3ca4097961a20e42d28459012d01463d68b0106d611640b685a910d601443fe407f85da29b455383e90af235fc59283a31b562b2c3fd86d6807701fc455400796162c1c273836b027a004431b8b0d0c6a18cc31d80471a621f147258ab30532074474380a51afe15e441c819103ae002c0968e9d0a2e27e4783803b160232bc3cd839705a60fa407b85c10b6e031c4928a271d8e1fcc13f86db06fa02842d987f5023e05447198ac50c9e03d45808493000e18fc40d82fd03b621ca07ac79908320c9447d872f02ae271452280f481ef00ec5808b0b002218dc586863b027a02940eb89f90a2e20e4096819105322acc52c8b0709ce0dac31a863301ee18741be856912ca1fcc4ae89250d22291c35f8a67063e2204057860903ee224c244831105fa058c44241f79602139c0fb8131116a11fa0fbc36b0cd62c0427383bf0f5a2214188811315a616a4484820b086e09e207bc011161618ec09e8399095a031c0088b0b0c6e18ec09e80a503ae2894583836b0a2e15ac2ba85e10c6618d409885610f5a0a3458684e714b22acc41c819100762c040e8829905d215a43cc806110ce0c5407b8219009228ec54289d308060f743a7851482c71eb418241519602224c05182fd164500ee0088b0b0c6e2c340528839025a3c1c023863b027a075c4fc81911d3a0744743829915661f1452c842b1c962c1c6988697007607dc4738dab1d8e326419b823705c20c841f48b2515ca058c2e080c706e2249451384610fe6138c05088370b6613dc7198ac506ee28a449081e9163614fc0a84163814a239c58580110c6e2c1c586863b027a075c4fc851710720a645598a5902c618741be856912ca1fcc4ae827d124a1a4452386bf14ce0c7c44288810f5a02bc1c9829d07c1058e58580110c6e2c3431d8047027a1f1452c842b03a202940eb89f90076326419b86971b5608dc1908d3105c20fa45928ae51d8e064458381f7107204b478385171d3a3a1c1748e4b06d618d4319828d052a15ac0c984e3026213dc15e864d06ed02960e8813d1616004431b8b0d0c762c1c1b5861b02c627e427385170f8a296421582010436154401d80a50b2d00ee55989d30dca200434c803b11a213143f984a30ea5086e58580110c6e2c3431d813d160e0dac30d816313f2145c52c87c507520744559842b09ce255c0e480c70b82114c53c80a5123208220e4cb0d124a289c4de8959133216ca052c2010c360ba431a86330cd6202c2b68131043211fc052821b00ce1224036849101e20be40e4832e843711ec253869d0649086601c8205895203aa0e8cb0b002218dc5868ab305d204f431d8a59160e139c1b586350c66131c2048399018e12c441c81910b82145c4fc8b7303a20df4146893f0ad601842c88445026220aa07ac4e309ee0ddc49081e9163603d451440f796022c2c58384e706d6004431a8633051a) (ReplayFast.packedGroup 6 0x1e9c238849500ce01ac285898880f72c2c0088637161a011c09e80570b82014441c808913f227dc0c8800701622c1c2db863b15660ba4273836b0c6a18cc03d861d06fa25743f982b9144e29040548b0b002218dc586805110722c1c03d861d0ad238cc7638047027a015c2e0808913f22acc1be87f30c6a18cc30689ed1e0e064474e8d310af235fc005863b00763a1c00382e91a3e139c473880104461af464c876d05c20fa432780bd085e029c260819b00fe23d427184f706ee24840f48b1b1c9628a205ecb0b002218dc586805110722c1c03d861d0ad238cc0238d310af235fc005813d00ae170404489f915660df43f9880119320b841f4864f000e347c1ba823713ee257415c88e70d46203435e82230c76289c520845d1d8e156c4f68f0703223a7401d8e870cd201fc56588f5017a111c1248454817b2a6413c84e3000a13dc13d83770d6e248442a81e91b561aaa054cb0101522c2c0088637161a20e458385691c66011c69885791afe002c65782d307d2193c0038d1f169a2ce4763813d00ae170404489ed1e0e064474e863b00763a1c148801f15960e8c08088f513c6097427b83771242392c1b140a98152224c05182fd0d5102a613e8279000a033c1a18477015e02a4440827111f6223c366815d0e1e1a7c1ef818e80f70044585863700a20644023863b027a015c58384e7165e2c342e08839011227b47838e9d000e02c469885791afe002c2db803b1d0e347c17682e906d618d431980c900c20374436827910f601f403d816d14da2a9c1f480bd13ee239c04b82f704fe1cd205ecb01195e0e5c3308b4d04e22b2c1c683a3020238cc1b789e30ca2097405e865d03d20d6408240bd85fa08d204bc10d14e9022631b8b0d0c76061c427895b0efd01465858b0704020144192839680a3004458586370c7604f430d8b0706d61ccc003820100ae17042738b0d00a201845168279154225744ad8ab904fa2852042cb0d1566255c1d9808513ee072404481fd12ae2acc42089bd148e1a8c52a82b9085a25bc46f850f0fea02544a188aa811316cc4cc89590fea0bdc04a827d128616141c94085961a061c4278085134a17fa042cb0d0b1621143eb822880af015c042839880af2c2c0088b0706d6015c256866b012e02940088b0b0c6e025c0c880570072000c09e803b05d22c1c273836b161a18d4319856b0f3204c404480bd11ce229420140bd88de02bc2b087ad10722acc352887d0d9a2a1448789c3060d02265858b0709ce0dac0088637012e064423780af0c6618d4023863b027a15ac09885610f5a1e64586883900ae0064001803b1d0e2acc00382e91a3e34c40c389511506256c5628ec70ad2213c15c8e3314ca392c10c86cb10a2041c78380890d9a2c0419886a4814b001c01c801116160ba458384e70c6a18cc05280471a62001c68f82ed118e29b455383e905ea2c2c0088637161a20e4583861d0ad238cc3278ec709aa3c1c0c88e9d1746000c31d803b1d0e01fc47388f50446118427184f706ee24840f48b1b1c9628a2052cb010092047408a832308be0b1409f80451676083a04bc01116162c1c1b5866b00ae186c4058561012e2c2c00886330c6a18dc09e81310ada2c1c2fe803900762c3455982e912ae05e407580f1094e13040948095041e0be43fa832f04c62c2204bc4ad0c36139c1b5846f015622aa02bc057010a0e6202bc0570731021658580110c6e145c5868ab3063604f428b8b0b002218ec02384b114aa293431b8b0d00f23c1c00385a5172a00ec7438ab31a3e2c1c273836b1a62025c0088b0b0c6e04f42838b950a0a145c01d800705d22c1c273836b161a186c2b187ad010a054c237827d03461b9c136826f02d20b6c41e8a191269025e41c819113e62a0c23780610ac62b147638569015e1eb47198e4b01122c041cb852c8113064474e85791afe002c586883905da239c36e88870cd21dec4458a6d00fe149c5538a2907d22c6c32781e90ca6025a042c517161a2acc4ab8929108a26644d287f50bfe025446089bc80af00445858637161a2acc58384e706d618d43198057107206440428b0b002218dc5868b07008e18ec09e805700b6064474e88390af234c465782d307d235fc0038d1f169a2ce403c8f0700763a1c17684e70c6a18cc044842f0dee224c30e8311059215a41118dab1c663b1c1908b2511ea392c27180e70709022658580110c6e2c34583863b027a015c03c836b0cd611fc2b583bf1616004431b8b0d10722c1c0c8800716020e5c1c9808916162c1c580839702da09c40548abc811309e404480a9157902261c987ad16020ba4273836b0e6a23ec0ae807701122c0417486350c66117c24380cf006216a408982fd084d0226544831111c20b6a042c96506fa0a342b585910ada054202dc36b0c3629e440587330411015e0088b0b0c6e04f45868ab305d22c1c273836b0c6a18cc02b8085094e259420c841d00b6029441c816106fa1e9c2b584710262019c07740859616004431b8b0d00ae02144fc8e9d027a011c31d80791e0e2c1c1b5866b00763a1c559800705d2347c27386350c6634c40448d7f0af220e4473800b014a0a0c21786f70c3a0df42b482230fe638cc763876d100232641708a690c9e029c260819b00fe23d427184f706ee24840f48b1b1c9628a202dc0111616)))) (q (q (ReplayFast.packedGroup 6 0x2de11b88e70d8a0f2c1d187a9145222e404e40a382c22c12045c001000e0b9c04980850c0e2c1c585808b0e69028639a8b0a809f000400382e7160e2c04027809309b2021439a8b0a809f2c1c585839707261cbc0008007160e2b1c0128b01070213c430e836b009e09e4024838f0e7a27d46bf8e8716161cd40af8b9f0142045c17e830f022a02bc201800314ee2a1428b80a3012a1fd44e1848b0926272413d87a9079607ac12886050afa0c22051c001158e00945808b070c3a0dac027827905ce028c5808ac7000200941c08b070c3a0dac02782790092045c17e84f1022a02bc1c789f5016e000400382e70afe040c201800314ee2a1428b8b0706d6057c1278605019a2c2c5cf89d3080a07ac1e587ad0539033658380f101da00d407281b4816f1cd458540a388e62c2c2528acc814332bc59c8d6b0d8a2c740128d31020201644f68f07158e014474e8eb11616271443d8399195e2c746b582eb06ca392c5838001070e3b1c719864f148a0274514841307462d342f48b430b1a347a027cb0109e2001c173808d00c21e7405180c5009d019e58084f1000e0b9c04680610f3a028c20c804f809e11c4397806d0afd01665838b0b072900960508059158e2c1c1b585710732041428b861d068201e4542856b0b82031c55083831c6627dc4fc85bd0b6e21b406e8f21152e2e9c53b8e4b00a23a740008f15178e008c743802506a20d0c05b845d14421bac300860500ce21544708b0b16023b1c40b89af09ce21ac08681a90222041a033c079018e059c1798f071a622c1c7258dab000e1b9c6b582fb07ae194c585806702761e62033c0071b563a1c5838e9d16163b1c3cc841d002223ec4c5810f062232640338816816f2c1c28b861d158e15c41a0810507320dac2b585c1018e2a1403c8023004a0d4402c8aa1070638cc68f82ed01ba34c45d38a771c9601440008ac51582290452387d5034236ac3fa8981000e2c2c76382430e5a27446b584e714c2326417d832d08e229b41ba83d704ea2c3c5c982cd0ca6104c01d40a1960a2d2c5854059958e2c1c1b585710732041428b861d068201e4542856b0b82031c55083831c66347c1768f0701ba34c45d380211c96014474e8001178e1eec23880af04ea35fc03d80071ad60cb40118e8701422f1c0828b070a2e1874563857106820dac542856b073217040638aa10f7611e4238805900f2008c585841911f6009406e8275015e21b40108a77158a2b0429d80bf016e1f544708a41117620441e58a4d045a044c1ef40b78c3a2b1c583836b150a145c2b883410ad604141cc85c1018e2a843dd847900f200040038023161610641798167004a14ec373872f08e2016447d80bf0c0a18040668e871a3e0bb406e82751afe01ec1c18e331e0e3c8454b8ba71c96014474e8f151b5608e416d83d71d8e129c05b8653002215f4087829301ae3262050c6eb1482291c3ea8621099236ac3348c9907ae3b1c536837505fe01fc3298b0f0141008e0108023003a181c3e9411389a61d1a083c64b1e0e35fc6988001160232bc3cd8b1d16720b4c03d8b0f0c9e194c04e8a29164a36ac0d38007193235ac0c084ed0349041628b861d08a10406175876514d21ecc53640f79452027207ace87013903be01c82030379039e000800703320b9c04f82210bd619d42f387090a3614ec058876680773c1c5148e9d007502f6585875c8153213434940a58002029450140a7800e1cbc55640a5800e07fc1a3872e814306940234097800e08944564089995a2c046b582cd142613b45d485ca810b089452b403b8e2a2e7412f84f700760dda023c04704ba13dc147837680ff0cec36280071ad501ee2ea83650af235ac175406793a626ea02bc08d023603b2028c3af1615011e725841480772484056800a8023138c163400b8e2a3a741c440079616004431b8b0d027a015c2e080070a2e022441c400780ae00445858637027a00ec00382e9161a002c01c805101620d440238051001618340524047808e129c4b28419083a281447d802f01d5011e0238b0b002204f402b85c10c6e2c3402888390112001c05883510322002c01c8b070b6e18ec01d8ab305d2139c1b586350c661e6423780af00ce27e44fb83511072000c55988e7066a01ec4ae8a850fe60ae4513887d0d46291c436880d08ba14dc25b407b860e1b8c45840679602012408e832305fa18fc4bf820480a3004458584ad16162c1c30d84e706d601445858b07001617f430d80070072015c2e08047002218dc31d813d00762c3455982e906d618d4319895702f202143d6873f01ba04c407580f10982025410787f5027e2c240d180ab07261612028c46f015622aa005c0570b82011c0088b0b0c6e18ec09e803b1d0e2c34559800705d2347c58384e706d634c40288d7f016215e441c819100160d4474e808913da3c1c03d84a712ca106420e8ec706fa281447d8c9905c20fa4033847f00fe014402388e71616004431b8b0d10722acc03d89650b662b140038419083a23ec1be813d00ae170404489f701620d4401d82e9160e0dac23f80dd10da028404b827905ee001436d86f51302221c4e889cb0d9a1a8437f407f81ba21b45808caf01421e6c1cb818104f20c941d1800515420e0c1af836f1c6602bc47a81d31b561f5447088351022221c0c586cc80cf) (q (ReplayFast.packedGroup 6 0xb940628925124601e46a181c701762c3430580bf12ae001c17287290d92231c391895702ce145c17b854b08fe0a0c046885f0d661b6407840c588ba350c0e381670e521b2446384b10a2e152c23f85710506023442f8a6f0d6603c439c8778817f02ec586895700f2059c00382e50d92007c4638d43012607fc4d68607045602c43cb824d0a2e29dc1b987d31102217c37c82f704fa029458581c7098e03ca03cc399160e02ec58680b700f22c142b440bb875e2c2a05cc35b0dd502de3168b06816b077c0f3856681632c3411584b3001d00d647a8034815707740f282da810b2c2c27382e70126131c2908607010a02c431a8633013e02ac43d40b3832a0c92058c735161502ae1a6849708b5029e423804d0b65028e65682850d8a2c74175876516020e8c19e86f10d0e028a04cc9e301322c6a051ccad03050266153833280fb1aec1ae4077800e17ac47d406f93a6142a033cb05000e0b9c52e852f0bd6068c0f8827080c32c1c2a68a5f04f10166173809880a32c3400787b6809f001c000400f801e2c2a026c00f161501260d8809c807b1cbc4578270804b153c1fa83fc801f2c1c00780250f71003e5838ac709ce00941b580010c3a0164024879508de0184033800700fa003c006801504fe089c026803d0b7e267403b80e714b617ac0cc80d90a3607ec0f080be807b003c00a8013001a019c02c802500022f1c037803d14b228fc1cc403d8002001c173800f044e18745638b0706d6139c024846f009a15fc01e8b0111ce02bc0558059004a019c5e3800d00260054037858b025e1eb41e5889d1ad635fc6568b390d8a2c7417587651a62018403e89c506ca3c1c72580511d3a347c0ff8b4d11723a1c0d2836f15ca3b1c2b4804e80ef0e6443482e7160e29645c687b5035e17bc4c584a903de1d7c48383dd0a9a1742037c7d70fa2029c3f9400f80ce01645838ac7004a1874051861d158e012403b807d0002001c0338b0706d6139c030846f00b200f40128bc704ea02cc05d80b902fa0c640bd8281001e005c283806f044a01d40588b0706d601842e085910732163c2588a59145502c62c587d50fae1abc4c587f30c6a0c5c53d80b505dd028e0b380a3172a0a7439a407d8002019c30e8ac7160e0dac273804908de01640128bc70ae6059403e80a302da1cd2051c00105ce0dac2b180dd025e168c2c5827d0f8a1f44373851d01c501f6003816505ce09fc113804d04ae21d403e8a7b12b604bc4274077960e26740b9873480cf2c14583838680932c1c0518001158e1024012831b15660b9c6b5803d195a2c74175861d00ce2ce43b28d3106ca2aac3058e870832107402c8f07160e139c1b58e4b00a23a745628049004a01643e28a59147e0e62024cd1f11f6059c5a6852f009238cc32780771ad62c940d28dab0d8a1f546bf858b15be0994097407795ca28a4058818d00022c1c1b584e705ce059c024841d083223ec2048e871e0e392c74e8ae5145201dc000803303b23b1c10689c5013901de192872f0b4605544e28076816335145c98ec701623ac475987e713921dec01d833315ba35fc45540b187b23c54008809d028e27146bf828915bd028e582838681170b9c47d852e80ef3b1c04e4067960e0654288899c80b32c1c1ca400b9d0e3a7412e8f151e0e0f6427b82bb074a1f9c4908a13001501260178aee807b016430e8ac7160e0dac01e8001004a0e641ca8387072e0e4c39a8b050f72163c2588a590b460574024831b0c162acc2a4857105ce23ec39789fa80932c1c1b5803d00ce27645838387160a0e541b5803d0e6a0e4c1cb83990002163c2588a590b46057402485c116fe162c3ec898a80932c1c1b580010ad61584024807503a9019e5838735072e05b42b985a301b901665838387160a1874563836b007a1cd41cb839901160164000802500a21ee42c784b114b2168c0ae806716fe15ac2b0857100ea01dc1c081d500922594252831b1266182c2a9867301be1a9a024cb0709ce219c47b804903f5019e1b5803d0e6a05741cb85a30726139c03382e911f600c45a88171095a032421a408b960e0e5202cc61d158e2c1c1b5803d072e1cd42d1816d0539013e71980f6807b107433040259616009458385170c3a15cc06e816d000200f40438734807b000458385170c3a0094003857301ba05b403e82e70afe089c5838734806b0ccc1c5402f80be2632012c08b009e000400382e700b2009453b8a850a2e2b1c583836b00a22f1c30e8399016e0254046808704f2000c58584e7070e0e5c39a8b9f0146057c0d587f511ce0a743d6807502ea00d41cc82e713ee27e406284a50e5e160433882f706ba0104348802f0f9100d63cc839308de1cbc4e189bf139202bc13d83cb03d6225412880b114b21f1406387890b2e299402a81fb04b200d401e84df0f9212a416a40b1945614a429d80b10ad502de0278001004a29dc5428b0700a202dc58580c5000e0b9c2528387072e2c14397857f02c2127450780ec816f022c743804f0002001c1738d6b00b227b4783802514ee2a1428b8ac7160e0dac72580511d3a18745858ec709ce1bdc3cc8387072e0e4c23789c504f22c14719872f015e000c2bf82671afe028c64c849d066e134425482eb00f610145a181eb14d2193c52280b7158e2c1c1b580010c3a16fc3f188e30d49) (ReplayFast.packedGroup 6 0x34c419682fb1d8e3a74250851705ee27e40388b9b09be2964348807d0476170453384810d7e2c04657805b12ce032c3cd82851afe02a47598a690d8a326432783a3087200d2038c36b0002001c6b58d31065a0bec0048d1f0ec60bb46bf8a6d0d8a1d94327806b082623d451483d91e0e3c5400080071ad63a740048add028e0aec7588eb3085e00ca035cd31021500ce3f389c906661dec01d401f92b62574019800116160b9c00384a117a6259458388d517021b1c582839907260e5c267872f0b7e06ac09a81770e6a053c04080870c3e2394026884700a2093c05785170ed2007c03983be8067000458587e30ba6089439a8b06806302b409540238f1a2c1a00fc07d108e1082004c00116162c1c0048221115500261038079006621ec018851701762c3405b88c708fe070c7198009160e007c585800715ea35146a182170812021200fce871c9627e458580711d8e35146a183df0e96007c4e28e9d1e0e26dc0038d6b065a0bec364872908c235fc534864f148a02745148b250746008c6d586c512ba1fcc59c8237144e32bc3cf8c9880472c340268d7f0a2e1d2c59283a31b561b1442388e1014e08dc01181b30bee01aa018c0bb016e00cc585807102ce2c34018827d00b212c4491804d0dd900c6364872908c226dc0038d6b05f60cb405b80bb00f23c1c0048e9d003e00cc4e28d451a860f7c3a58b0b1d8e02c40ff8e870cbe38cc0188b0d040235fc0268a690966193c4238dab164a23d404e8e4b145100c619280bd017602c42ca82e5016e01e40198b0b00e221ec0b38b0d0d92231c6a2803102ce0b9436488c7014a3512018c58b0fde1fc404785a304e20d0c2c78030817b02ec05882e5016e00cc585807102ce2c3436488c71a8a1f640cf81a30b160c94052c7f70ff22c1c39a808f800e021c4a185df04ae02bc1b9804d10fd01c6582803f09960332035c51714fe11fc09281bb03c501a600380b10b6a182c2a940678162294c2da405d8afe0934305822b0b6500ce463859505ca001c0b38021011a130c05d800900ce29bc038890f161a01343948b0b017e00cc034805d00d6217c2bf860b0c0a08ac2d9819b12ca13a430440339a861ca42ca80bb161a01e40048071004229bc48780671616023c05f88c705ca001c0b3808d0986013403780bd153a12cc01984cf0336185c58386f7094900ce58582e501e603b40208033038e0e642eb80a515d608fc5838a21097e0e74392873b044a119205fcb0b011a0a0c0b382e509821374244813301da0a4c03780bd073211ac155408f918e1654172800702ce008404684c300ce29bc038890f05062bd46a28d43042e1ca431a8633084e2b6426084dd026603cc149806f0082023a05ecb0b013e067c39a8b0680cf0234172803f00ce2c2c26580f280e3059c1728b05164e297458581f10101019e003808d00d215fc05e40098b2a01e40b380bb161a001c172895700ce0cac064806701762c344ab86c90e520e6c03c8167000e0b946a28d43104e20b446389d113962f2c58583c3018a019c4e9832b05ca0024046806901d9002603389d11a8a350c416882701762c344e583c312ae02dc364887b07be00140f580d7040e1b2443d800503d601c406a8d451a860f7c0338b0b105a209c05d8b0d17960cac05f89570e520e6c03c82e515ea085c00f89f713f2030c58589d1161a272c1e18bcb12ae001c17280d90a2e27444e583c313a60cac0b3860b154a29fc2a484d31202071c2d780090b260a1a06cc7970fea0c1c50e85b30bf206e42a9812113062a72061cb0103fa134c14b8aa50f2e1fd41838589047a06e4513835d05b6258c31a8261018501c603389d11a8a350c416882701762c344e583c31796274c19589570d921ca41cd8079016e165446380d9011a2874123887b07be2a9400284d303d6299c2e48b0100e2162c28b898e81b32c344ab8167000e0b9407680e900d2071c0dc80d90c161ec42f2855281b316d428b803081af16d455284d314ce17242c5807116010316062808d143a21ec30586270bca11fc2a58b0706860e5c39740c9960a00fc29780c9018a033403480f2819b2c1443d834b14962df458340c9960a16c401f8167011a021c43d834b004e038452540c58afe0934305879681870c5c15882b3063101c63f787f101f60c9a033c0bf01762c344ab86c90e520e6c03c8167016e001c17280670f2e26144c4809506a215fc0618425121e09ec53781eb0daa01c405d8950818702ec586895700ce1e5c003859505ca1b24394839b017e261404a857f160a00fc52e8b0b09960e4407986e100d219a2038c5711a8a145c4fc8547144e117452385c10fee1fe45838a790795019e2ca860b00ce182c2ca807902ce001c1728071164e16c41a2886300ca21ea038c60b00f2059c06280c90b2a059c17280c50dce02ec586860b017e255c36487290736001c4638351097e02542a9824d04560874058872f0a2e27e453b834301860dcc43d888110be017c37c86fb144e2c1c205831105820b0c03840c98a862e542a040679616059c1728b05164e019c0f8872e818b182c05f86c90e520e6c0b380bb161a001c17288c71a86071c22e80c506a212fc04a8553049a08ac10e80b113f229dc1b98901110219a437c885f05ee289c26b80f0818b02ec586860b017e255c03c80b7000e))) (q (q (ReplayFast.packedGroup 6 0x59c00240c58966003a017cb07077a00bc30e8b0b09ce001c06a402f80020ef4583836b1616139c00780c5011a0bcc2a9857f0a0200ba06ac001011a0bcc0b385530c1614042d9896500e10316007891d09c2259437b40bd93c6108a05dcb9d04a902ce58380870e6902b674e80ad069d028614d80fd0675027e12e89e50845024658583af02ce001402780850c1606ac0148090809f013c1d78b0a81232c1c05e404f9616013c58381ab013e0282027c00f160e0e5c06b8ec7009e00045a98b0701aa07fc7438dab1ad635fc68f8091195a0a6c3628e4b0fd638cc17682eb0eca2c94514843f014a059c077847f1e2a0e5c2df816f03560f64783854501762a5c1b080110ace0adc05980c513f902ee00085bf0ece02ea06bc167000a000428b85a3010e01a206ac1ab044e1cd2069c15b162d0336199800915b902e605c8a408197090419c88cd048a170412d8b19077e23643d688bb045a2212064cb07070d019e002800700cd031600a8abc81130a2c04440c388d2049205fc00f042900f6003803c817b1cd458540bb85ce179a05bc2e70cdd015e02b8afe806f00dc047400b80162c3205ac00f0bb902c617386e68157001c31340a9832e2c1a053c007106502963b28645168d0266400807504e501460078050811f34c4276818480a301442ee4007800e0002045c007000100160028b0c810b029c586401d803a2c32007c00f161902063218b0c80ff0ad4586407d83fa2c3203ccb2b161901d63078b0c80c3216c586405190aa2c32026c3cf1619012e4fb8b0c809329fc586403b95562c3201ac849161900ce4258b0c805727e458640298002001c11385ea804f0ebc585402391c61bd4441401f96021bbc0e288828037247c586400b908e003c59e400592ca255c002800b004612845e9895d12b62c1c1b585bf161606540008569160a18cc31a82e7000e006c28b85a30162009c0288087013e249412787b50332180428d81d50936084c055891507e607ea00dcb0702ee35fc58581ab029e0dac2df8195000215a47198b0509ce392c3198635000e35ac1738ec71d3a19ac3b3801d1a3e03bc1768a9905d601ec01489ed05ee27e4783892500362bec327801f1b560ce4167871f13b601c407f8a6b1d0e29145688048803f38cc0bb8d7f1a3e0bb403d80071ad60bac57d864f0b7e1d9c0778a9906d619ac1738b2511ea28a400f872f072500a60cc800101de2c1c2df8767009a0dac58284e705ce001c058802700a20eb4038892502fe11fc0fa80b503f626d41a4401f93b603fc07a401d960a00745828a59160e16fc3b38b0b0356053c1b584e705ee27e4492869100761afc113809f0a9a0f7402a804b0d0611fc0fa856703da0b6a00ec16b004d006e68f80f900fd001600d800512b6257400f84a117a60074585827d04e20e4c583401d85ee009a00dcb050ad22c1a002c9570002001c6b58d31065a00240028d1f05da29b43b2800b0046257478a801f05f62c2c319863505ce3b1c74e84a10502005c112819f0fe6293c0358f071726104c4ed83d9011608040ac836f1d0e38cc6bf80d311ea2b7400880991c9628a2002c95b0016008c4ae801f05722c2c4ab800105ce001c4b28a5900662c1c2e0856909ce0dac03c812704fa249434888030d7e145c5478a85006a00ec11284a900e2001400d801d080201841ee8b01005600a440080ea800b005c583836b08fe18f41df8005136a1eb403a83dd00aa01cc3c4819d036d01e62508bd312ba256c17b802680e70c44470898a80e30004046825700da017c304403b96161cd201acb07118a1cd2013c04d0075007e011895700022c2c17380071d8e12845e9895d12b6089c043809f0442016c12b8d7f009a007c0138569160d009e5828e33004e00cc2e0803505ee00ea00fc07116160004110822700b632b400382e7013e008c4ed8e87003e38cc2b48b06803f25745e984a1009a009c68f8b0712ae00040038d6b1a620cb4142876505f600246bf86c5169a104c1b788f51e2a2b747638e9d09423c1c1ec8e4b1452007a038cb050ad22c1a01dc3cf0b9900d6583836b1c9600040038d6b1a620cb465682850eca0bec32786c51602239c15c8009024e2494351880100fa200c3c48c991b56145c051808908ce23d44e2803a8067285449280c6804f27b452788490b99007e04c80111d6200cc759400b960e008c00f803512b6257415c895700022c2c46a8b81160a0e4c1cb8a0900e229642cb836b0016088430180270c81002e4ab80011616235458283991c96256c4ae82b914b2165c1cb80350726253c1888a090e5e259436384c1099e38cc20b8dab1d8e12846bf804d00162c2c0008143035a1fca005c07300161d0402d82710b4601d41df400b8002001c6b58d3105f60f5c7438009160232b440086a3050a32643c486c50146022447a89e3001501ce585800112b625943f983cf05021eac0df873480e3000458583970046007c01a83930e5e105c74388d51b5634c468f86231c66255c00080071ad60bec1eb832d00120bb45368765164a23d474e8b0b072e0e4c39780870fda32b45a682cd044235fc4ad895d05723b1c2508e330d963c1c023405b810e1fb201ac4a117a60144583895700022c2c46a89651516105c7438e4b12b6257415c86cb1e0e0e5c1c983991c662c145c080071ad6) (ReplayFast.packedGroup 6 0x34c47438b0f014a2d345928add011628a438a89e3017a003427b82a701d6103c05340138002392c005800501ca0f6478a8f07006600d42b48b05144e38cc76380d91b56001c6b58003195a2c741758b0105ce00246bf81410f6a145c024801d1a622ce404c86c5161e029464c8b250112290c38a80131d0e278c05e800d09ee2e9c5d280eb002b23bc49084ed005e0c32009c001000e08ac1738093149100365ce80bb15aa13dc186801680172c1c1ca400396160004001800f000a0034070822b00162c1c02d8734801b182c5838003001600a4078400b844a067c0ac400380022c1c001800b0616014c0068015002606ac1c081190e022c2a009c001000a03945828b07012216fc0d5836114b20f741cc89b500c61afc0208b0b00020b9c05984a901d100365858b07070d002e0038d6b1a620bec0018b0716160e1c1c986330c6a0e5c2568e330e5e003400582d111f636ac04d83d71489002e00983d71b56006c00540138002392c1738007148a194c1518082801b00045838b0b072e0e4c3978387160a000c2548399000e35ac698832d000a0b9c0078d7f0042003416887d900ee23ec6d5860b04fe021c59280a901c62b343b28a69006a012c06e8ad1167208dc3b986b6801b008400c8b0716160e1c5828399000e35ac698832d015a002c6d58b250eca2ce411b8caf1932200405f80350059002e0008b0716160e5c1c980730006001407280130e5e0e1c58284a90c6a18cc2778167001e036416480850c1600a4055873514e61eb40058885015e0032010c0010032001400180e5160e2c2c1cb83930e5e004c1c38b05095218d431984ef02ce003c02d80d111f629cc03987ad004236ac06c82c9010a002c442860b015e0034055402180022c1c58583871c66392c00c89c5015a001400180e5000e0e5c1c9872f03fe3a1c5148b1b1d8e3c1c1ec8f15013e13dc0758921061a2b5438a805b11f6004c0688a730f5a01cc140836b160a18d431983990f3635ac173800f1afe0084657802d193208dc17f86c514b21f145098597175200943f381fb0102042474e806105b5003601382a5055e0034069402d80020014007809900ea012c03485a51006037c2e14021960a34c40038d6b001235fc59c808f0d8a0b3464c8a13169a274c5d4874b1a3e29643e2833e803300040028003000e2c1c585839707261cbc0ff8013070e2c1425684a90c6613bc1cc816705ce003c00c80210036023408d806700ae026c03880c500ba01bc025802b0e6a23ec019804d055a017c036809914e60b6c03982b9022a1eb402a83c910fe1a34149899b0e4a1d040614017924203aa009c001000a003c28b85a3010e01a2006c001015a0014072800703fe242c0b38e4b160e0b9c00680130c16019413c847f013a033c2a54013800200fc719800501ca001c0ff8e8707b23c546b58d31065a0bec78382e70012003c6bf80a901c6021401a8033009636ac16d827307ae07043298d1f01aa01ac050871517262b741298ad5067a28a44f180bb061a0d640758ec7124100360008121000a2c1c17380f3113602dc04a827908fe030c245809c80070e640008b0701ea2c14006800302ce016400b801b0026072a00bc001015a03d4582800314b2059c02c845d001a001400b8001001a000c07a8b0502ce01642d18a5108ba025c00080f5160a000c52c8b0706ce059c22e801505ce00e401681cf01820114135409784f211fc1a18a36802f1cbc47d81cb0d5e28ac05a808508fe286c30580b8802b13bc5854003800202b400a87d51482299c5328005010a00ec30580b50a2e03640738b07001a2c2c00988e1003603d458282e7001e0e5c0b388fb04e21cbc01e809714e602ac04a87ad110a22642698b19028a07ac001822f080d00565858b07001a004c1cb81f88027005c078400d801a004c00a80d1161503d65198b0681e31cd458540d59afe001c6b580091a62347c1768a6d0d8a0b2c17f8b4d1932026465740d180021cbc02d82708107000400382e7121624345d389c501062a041c080d0815b2c2c1ca8b06813b0ca400040819d8e2c1c725878d032628a40408f07013900160b38004806300c40a480ac818b031406a402b818a00aa025c0c500950266062809880a303140284067818a019a002c0c5000901a60628068810b0314042401d818a0072005c0c500150176062805c801f03140074011818a004204ec0c50139011e062804681df03140b040ed818a0dda040c0c5010103ae0628268817f031405f407d818a01f203cc0c500f101d6062807481cf031441b40b5818a02d2030c0c500c10396062864a81c703144a840e1818a16ca026c0c50099037606289a880930314024403b818a00ea01ac0c50069036606283bc8067031401940d7818a24b2066c0c50b8d02a606285b2814f02a405340c5875e2c2a053c30d1241022e6b586c5019a0b346ca8d97118e1b241b9407f887e097201bcb67087d00be6b58211006e1c5418080a8804f13bc569401b804e00040538001005e08ac045808d1616003c58380190042035c0b382f300ba0ab4036805f09ce0dac03f808b0032008406b8001011a059c179800f00ba0ab4017822b1616031428b80d911c6008c442801b0f5a09f414e832481b300040178b0b160e139c161889280ff11dc03f82c3112501fe471807e81af)) (q (ReplayFast.packedGroup 5 0x260008019001600346d587d51c962c1c00780050026033401580c9160a000c580804b0132326428b8e3301c2035c4738d311e0e182c65680071ad6002404f84f7003a24841868011000a000c580800b00a2006c0078013019a00ac025851701922c1447380e10076182c0738e6117461dec23f801f0c421bac51380ca80232b5438a80250002003c0028013019a000c580801900161f5403c805100560324582804b0132326407080d707b23c546bf80071ad632b459c86c511ce34c4783803b0c160b9c0048a25144e1d6c37a867d0b42008c3388189055225ec4bb846104f61a1c008843900863a741998d1f0fd201f42eb894703e5009600a845d143629644f3875b1a3e1a1c06d40218ca623d415383a2802f000400c87d50036003c0028013019a00ac0648b0500062c0402580991932145c71988e71a62038406b860b000e35ac6bf845d1436279c3ad89c501460d4a00ac00f000a004c06680031602006400587d500f200ac0648b050096026464c8d7f000e35ac6568b390d8a34c4070803b01ce00245208a6714ca1e0421c80430666347c3f488ed0d7e252c0f9400d8002392c005800f000a004c066802b01922c140018b010032012c04c8c991c66038406b83d91e2a001c6b58cad163a0bac59c8b0f1afe1b146988f0700122c940448017014a28a438a809f001a13dc5d38ba5002a007200cc019160d007678380ec8033003c002801301c2182c0d580290e69005e7258b07000e35ac0018cad163a0bac6bf86c5161e00da009c0010026005c74e80d91b5600cc115800b000e35ac0018cad163a0bac580800505ce00246bf8b071c9600740108e33004a039400c8f070092037413e827102be06ac4ed8d3116723a1c07786c5161e029464c8b25011228a438a841500fe00c41ac80ed1d8e248200cc025003a004c0058018804b2c1c1c9402191aa2c1a00ecb07160a0e1a009cb0700420004583836b001600140728f0700062c040038087002e3a7406c8dab006a08ac6b58cad163a0bac0078d7f004a000401980350016289c58380031602239c003822b05ce021c2bf88030f8a031c28b8049009603742e086a308ce004c2b488b9003a1e22012cd1f009e07fc2f58069053634c4743860b00962c3c0528b4d01de035459285131c663b1c02340218ad22c1200cc001000a038c3058033006a289c173800f100612c422e88fb02ce28ac03380b108fe27fa00bc001160e15a47198ec70016157c06c8dab0456001c6b58003195a2c741758005001235fc0728f071e2a0f647258017160e15a40058033006a2c14513855f14b2004c06e84b0802f347c02781ff0536) (ReplayFast.packedGroup 3 0x583800100062c2c11088aa80072c2c000800f000a004c07082e700123a1c0038093098e182c0018b01005229245838393007a118c13e80be80133b1c0038d7f1ad6000c656801916721b1458e82eb161e0324719807b0c9e392c010800d001236ac725800f000a004c066802b01922c140018b010032012c04c8c991c66001c6b58cad163a0bac59c8b0f1afe1b14070803b01ce005c0058a2514ce299400a878113c610e419e400b8002392c00b801900161f5400280031602014400d8b07001e004c066802b01922c140258099193238cc4738d31000e35ac6bf88cd0eb619f4051877b06a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840042040000080800000000000000000a0008008000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840042040000080800000000000000000a0008008000820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840042040000080800000000000000000a0008008000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 75, 87, 101, 103, 175, 183, 206, 213, 218, 230, 235, 250] 0x4000840042040000080800000000000000000a0008008000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
