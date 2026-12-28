import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c15d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a473869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11318d) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe0dba372)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb4561234)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1005f925e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10a163) (leaf 0xeedd63aa)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd5da4346)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d452825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xce595242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4781f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb2362)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1318b2)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c428831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43a839) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10114b) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2444788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1121ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x112a23)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xee5d5254)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b1360)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d86d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf025c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2f45682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x130830)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102151) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124818)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a5) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x129822)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e460881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12681c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615428)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x15629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x131832)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b44682d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x12622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a869) (leaf 0x13a844))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10f1ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x16e2d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645488))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbdd742e6)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d875) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef3dc)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a824)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63bc758ab)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10c16f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10c163) (leaf 0x12b826)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd65a5348)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10e615266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1141d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeadce252)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1962ac45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394668c5)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e434859) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10914b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10716f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12f82e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x107163) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x102dfe260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb224a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10de14266)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc4581300)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6d05a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1101a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2744681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124898)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1298a2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x14e29451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10215d) (leaf 0x12689c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134838)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcba27ac2e3131d13ce3c6878f133d13c62b18a0f0ac10b9e173898e89db1e04517877e89cb1c3c495885289c30e7c4ef83a089bb191c4a5867e89971cfc45f4469872211a2263c1ef03a1131632384c0898726441bc838101260eac196425393160414200815e849b094c12644c1929a19fa25fc34b0c7e172c2e244bd820a0e6225dc5e7065512e61a585cb0c0a171225bc1d113ae072a0b1c163131512d634c84ae89671b4436b899e89631e0c5158786895f1e443c5832e895b135c3c8876489570ccc22044a98ace261a252c7ef09490aae15582ad0651129e15a87d5094b1fcc19744a38ad6261a126c24d0651127e28a8513130e02cc24ec0c701920cb2153c2a9054e0ca215ac7d1056a1f5224dce231c6510162028c608933101462f4495880a3172249c40518b512462028c5887730ee45ba448f87722dca246c3b916e1122e1dc8b6e89130ee45b643d587aa2d9a243c3d516c912161ea8b6289070f545b0448187aa2d7a1ecc3d9169111f61ec8b4688cf0f645a2446587b22d0a231c3d91681116e0058b388827104c573444d88262b9221cc41315c510de2098ae087a70f4c56343df87be2ada218c3df1569100e2018aa8878b100c55343c195320f041e28a8a88530f045434425930a17aa211c9810bb510864c284ec883f260426e441d925e144c331441b931201fc20cc3190175105e3dc898f061a0b8a151c2a30651105605e8988880b31540008c5682bf057c4c54045931202ec02280be87b32cf41a58b3e87ab2d6c5ae81079316041a1e3cb4b138e2d321e1cb77024e2de21dccb6906ae2daa1d9cb29164e2bf44e08afe80172bac005840908262c8c1d98ad715ce2bdc005841307a62c8c1d98b2516162c3457e8aff15e62b9420a8ad487672c545898acd137a2b3a005c4170832104c574840915b6101456583df157a0f641dc83c3078e0f541d9800b1c6238bc526400b8016296a1d9c3b314d10f561ea8a72878f0f1c54043c387862a421dcc3b915410f661ec8aae88332bac57d4417882610241e98b0f16222bf457f8aeb15ee2b9c56c8415958e2afc4dc8ac087830f0453a833f14ed0f061e08a7888272b741a88ade88130f4c2028ac887a7102420983d3078a0f0454d8a9d152a2a245458a8514f2070453b441388062aaa204c3df15711016202840307b22ab2202c3df1575100e551800315490f7e558834115650f661dc83d3153d0ee61e183b9151d0f0e1e383c314fd0f1e1ea83c714e10f561ea83d91c5e38b452543d9801629621eac3b314cd0f4e1dc83c515190ee61e183b914f90f0e1e383c314dd0f1e1e383d31c5a38ac52443d38016295a1e3c3b314c90f161dc83c114f50ee61e183b914d90f0e1e183c51c5638a452343c5801629521e1c3b314c50f061dc8a6b07820f0c7138e2514850f0e0058a5087830ecc52f43b987720f047148e2714890f060058a52877329841d9c98314b9002e4bf8a4e801300244fd800a872f00244fc800a872300244fb800a870700244fa800a86bb00244f5800a800f00244ed800a800b00144d7800686af00144d6800686a300144d58006800700144d48006800300044d38002869700044d28002868300044d18002867f00044d08002865f26144c0899a865b260c4bf8998865726044c28996865325fc4c18994864f25e4005432592ee002a191c95f00150c7e4ae800a8623256c005430792b2002a17fc8f300150bc6412800a85db1ce400342db8e6e001a16cc735000d0ad63988006853b1cb4003429b8e56001a14cc729000d0a5e37b800285171bd400142898de2002a141c601000d0a062ff800684ff17f4003427d8bf6001a13dc5f9000d09de2fb800684e317d400342658be6001a12ec5c30005095e2e08002849316fc00142438a76001a120c539000d08fe29b8006847b14d4003423b8a66001a11cc531000d08de2978006846b14ac00342338a52001a10fc5010005085627d8006842713dc003421189ea001a106c4f3000d082e27880068413131c00142078986000a101c4c10005080625f800283ff12f400141c18976000a0ddc007097200120dcc007096e00120d9c007096a00120d4c007096600120d0c007096200120cfc003095a00020cdc003095600020ccc003095200020cbc003094e00020bfc0030946000209dc49f001104e624d8008826f124c004411388ce0022088c4630011043e1968008821b0cac004410b864e0022084c325001103d6121800481df08fc00240ed847a0012075c23b0009035e11c800481ab08dc00240d184660012054c2150001029e1098000814b084400040a38412002204ac1130009024e08880048123043c002408f821a0012046c10b0009022e0848004811303bc000408781da0002042c0930009020e048800480e3023c002406d811a0012035c08b0009018e044800480c3021c002405f810a001202dc08300090166031800080af0184000405580b20012029c0570009014602a8004809f014c002404d80a20012022c04f000900b60268004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1961a0807900c9109e1a0853f0c290d761ae87f9104d0a5e14b8580801300244bd43f9904614ba1d8c3410a51064e0c48192851f0fe41c183b1051e109a3d5c2bf13be0b023d4c06d00b60af23d3c05f01060af2350c2c313760af2330c1c913a2073232fc98d0cc2282432f411586ae0eb407e816d01ee045229ec51106a21a843ff853c8cbb19744c6465b8cb6263237dc0010df51e961c188f48f4321544c84497872e125a057c0af130d0bae175898e8f3f0ba44c745638ac6261a2b0c561130d1e761a8853c884b041c21242178002085a3cdc35d104d0de61bc89908f2f0d2c078479586820192059c0b3130d02ae0558986815b02b44c340b18162261a015c33f005505960b2898a848b00141224381870226421bbc37713210df61be899086f70dec4c8437f86fe26423c6c383084d05860b0898a80bb000c02e45c586961712107c007041d1e0642b89908edb21644c8475f872e25ca32cc65913191d764288990817702ec4c4458d8b1a2622281c3410a0516462c889888b0f161c4c4458f8b1e26222c4c5891311162e2c58988894300242504423932203e4132824908450ede1d883b71339119e34684f88873119c21c8b3116662ca459383b30eba10e459883b3164e2ca4599859d162a2c645818aeb08051d764c380cf16262c645818aeb080510e621c875d0ebe10e45758403160a2bb421b86570cea10c41e286bd08522a0c4d98a848ebf10e457f8b0315d6100a3aecafd16062bac201474f9296191c2f6474b88ba041422d473b930e1b1c28984a88e7326240fb8043017513962728990867b0cf41944473801211cc25040bf817e262239bc987019a02b239ac8c3146222ea35ec6bd152d16ae2d58df68e6716ac6fa443988722c7a33ac6751585195e32b8ad08e631c3c40787d08e5f2634288872d931a1a3c32e472b85f61c3c3ec428d99960a34666472997fe1a4c6004727931a1a3433082650d0d1c8e68c87f51a351c76022832c8e2f30ec0fa8c388e2b30345ff89d918011bf6665879319991be63fd899e8def020403e867e85c70b8c4c746f5845e0e8a275c1050741012e02584eb13111bce46886268de3144440786ef895e192419746ed88f6074a0b3c16713151b9617489e105c51b864c8821d07560df236fc52509811b66302860b065507d60fa86ef13111b360ec81c88bd706440c7832889931834307832a88b710342f54409867e13221ecc73f119e1da21eac98d0cc2285432e43d3931a24b41e3c5cf0cb10ee62f2868d0d05030e4c484151376030a005c3c70d9a0ee41ea83df16b20f640058aeb07a62bcc22d83b3160d002e22d83b308122c2c590800b16751b361e18b82878f2e545c986cd078e2e12366c3df16aa121c247847d87862e021efc47d0d9a10e459083df08122c32366cb3708722c745898b15166a2ca44e18b2688730f7c5848aeb08070f0457743df87820f4c57a43c188721b3436c83df08061af41e046d98cea2b12366c65715a51af635e8989152613ac54a46bd9526012c54a46b5988e001c62446af990e001464446ab992a1d0c64b469d8d3a26246a9831d1aa11a766a888231aa51a666e488d91b95113670983971c29104e70d80091c3910261e98af90826195c2048ad687a7113434c867507a51a6632b8ad48ceb2afc4c68515158119ce63d823118f119b64c6892d0bae1962333c0fd02da059a0b1c98b02e200fc0b14657959a0204567464f998a336466d8ccb199a32fc4f38cb68c9b24b431a891e8c931c243b44645901620244cf462b8d1e1a34257421b8002092c10d429d8f121e0c14e84e7065d086e10d82168c4f230c51988bc8c47197c4c6461d8a82133c26446158f6e142428146139312178c308c53f0a820caa300c9890a32162411f86848bff2634497865a8bf736a41da8daa85330a6c14c85fa8bfb263413b82650cb517ee3e78a370fad09064c48237048216222fcc5f50d3613ca2fbc657131917d634e86a1095d17ce03b832c8be334644008d1a8bdb245c51b891e85470a7c15140d58572035415f45eb845e0e622f4c2af131d178e4c4858b046a17762cb832e8ad315a44c345db8e921d2c195404b8096262a1f4c3ab075a0cb21f1c3e307d226722e1c823131108d64c4858b046a161a2e0c853132116fe6d4887d1b5516ee3fe8803065d16e64c883ad01ee0df22dac991075a03dc1bf45b383de046425b45b1844e0eac2d7c3a313920e7215dc227059a0aea2d6c5bb0b7a267a2d5cdf1126237ca2c2cdf908be37ea2c1c745117916063b7828b0ec915fe5d98bc88af716642cd852a8ad714643424567940616422b2c5131319030606089888a0324fc2804559931605a44e481628aaf13cc3b145559bba0e0c6ef455393aa072227dc1eb09f514ee6d48dab110e22241974539865e14de38487d88a4f24fc4a384f28103020429389888a6b33bc68045339abe0d746b0452d9bfa14b2298c70f132102f64c481ef017914be4c782a105c50e461c88e068a5b0e44702452b928a24f44cf41938326263434686888a5314fc28142e585ca263a291cda9075e36aa28bc761145e1d7a1c8ce010722380a282c9890b0e283c2c4431189f219fc1888501928e267a27fc64b0c920caa278c4f1130d13f64f482e489f706240e3416982d2262a27cc68914461a0227bc23f04fa) (ReplayFast.packedGroup 6 0x1a1247ec4af065e1c2c1ec48fb874e0fec1d048f98b8209fc3b641cd838e273c0e644cd899a102247ac68d0d0d23ce46785398e1e08563b082150ed1129e25384a50a2214e2478c4d50b2e15a2477c70f12721f42476c4d911ba1d82475c987101a1364474c9870a261b542b148e583ae079425b48d5931207bc05f489b8cb208ec31141a58962226a0d1c1a3034a057a466c9390e61232636288a50d7d22e647088c9118906360c6818b10c522de228845f122d22d64a5887b0c5612bc459c5e50d0d22c61cc82b9020e020427c48af831221aa456c08100f6161a3f4c2310fd20ae2455c8e111962312454c141138a051a453c4d108111c0638087130df5229630386030655228e269840891430cdc19a83289137041422e874b0f0e1e0c118840f0731226619784af0e361e22449c9910eda1e0438585d3065d223e2e9865a911b1c1437d48898a22197412187d490f714643478689142e1a1243cc87910f60cba443c331068a264419ec92d12310cee19d833c910b00bc08d802a910708b410b487f81ee05121c4c98b02e60fec3c6838902c921f637386be81ff03fc3cb434f869e0d341944877827a273409f4873828e21c60b68171065921be18682ee90db182446b862690d707ac0ec811903a500de01b817102851bce30486f290cf24ac48c48658a92140a431c25f04c20ca242cc63513191c7e38f86fa90af34a4686882399e233e23ffcd831b3d1fe66c18d98892b35cc6a384948feb347c69946738ce6343a3f8ccf51a111f966688ce68fc310dc65d47d7994e32ea35acca719811aae35a86aa8f9b301460c47c7980a307a3e0c52917dd1efe5ed8bee8f7b2f6c5fa448989122f221e1c3c317451eee5c48ba28f730f0c5ce47b397122e723d8c6f91b5a1ffc6cb46f98d3a1ffc6cd469d8d3a1be43fc8d748d3b1a746c246f98df212543fa8d488df31a643f88d348d331a643f28d208d3319cc3f08d0a8ce719cc3eb8cf68ce712443e68ce8892312143e38cd2890b10dc3e08cbc886f19cc21b8485092231aa339c673195110de2f784370f7e30c22f7c5ef0f76306a2f7c5ab0f72301a2d5c5290f662fc2294c5210f622f72290c4890df22f2a244c48109122ed2240c3c309022e7a1e1c46307862e2a277c7bd0a0e0d0432085210a51126e36b83971016237c49b8972864325b42f7420592da13ba0cec205033901be102806e84cf0c8413344039046100c58143c18782208a214c3c1163210a434c8b2e88c70f04231849b163515562aa85aa902f155440b4807900e205a42acda71b71214e6d28db890a3369c6db484b9b4a36da424cd7b1b21211e6bd8d8e908b34f432b48439a2e34b2420cd151a5920fe68b8d2a907b3454695483b99de340a41cccc719b920de6648cdc906b331c66f48339992337a418c49319651c5e38b8cb2880b3094202482f984e1012416cbfd182120ae5fd8c1090532ff4609482797a22f9a21cc4391781209621c8bbe80172efc0058ba890472c6423143c190460f04578482395da2c12209ce0b0825207e7048412891f382c70744879c12383a1efc3df174d11f61ef8ba488730f7c0058baa886310c45c643df903e11f4247848708720f7c5ab481f88622e4240dc431171d104e7068412872337fc1c845ab9bde16aa40bcded0b551cce6f58732902b37a439945559b8e1552403cdc50aa91af66e186bc900b370435e46759b7e19d2400cdbd0ce91ffe6c0869d8ff235c232bcd4f0cad12666a684988a67352c299869d1ab114ce2998d668ff31fd43fc8d450d3a35523fcc5331ac51fd669887f19a3a1f9668387e199e61f5e67287cd999e1f1e65c87c18ce63292249cc7509251c5e63b8492891b31cc24646af98e21232245cc6d09151aae63484848ce7124435586af18ce19cc63e46af8d5e322a355c6ab1931101661b8404890730d424144659866119235acc2f086d12463df84910d6a30b438b8c3c8d6b1ad462547bf982e1eee60187b997da1ece5ec87b1978e1be65d88489973612061e18b8688c72cb421443c38d320f0c2448481169e2cac23143c387862dea34ccb1709372bb458043c5950a0f12226ca830789104e24d8413089a3862209c4131c41126e24d8699089a385a34cc4131c3d15562aa8ddb0d3237422aac5551bc91af635e8dd90d32373a35ec5551bc519d633a8dd70d32373233ac5551bc1195e32b869d1ab9195e2998d6a8933126434e8d5a893314cc6b44495892a1a746ab44958a663592249c493092a19cc64244958d5e324a249c6ab1941123624684930ce6320a249c6af192112363558c9e8917122c2468673190112363578c8e89171aac64e4485890a122c3398c7e89171abc64644858d56326a202c405090a1c5c62244858d6a314a241c49909061c5c62144838d6a3142232c49508ca1c5c62044658d6a313a21bc493086e1c5c61f44378d6a3132218c431091a10e45a9848488630f0c5bf44298852122c241846516a110a61e18b7c878b10dc32b867508620f1421486bc8bb317644c646498b9e18fc2e2431d90460c744c4461d8d161a3c348868d065e1914324412b8db2176c19584e90c3903c61a5812b01fe03c22f8cd191a3617c437c46f592561caa30ac98f054a0c3437245c3872e25ca2c0c8d709950c5622886f485d30ba418a85c28a7f0d2c19b80f301e1))) (q (ReplayFast.packedGroup 6 0x1e1a4bac9b313111c664c782f905e604644a5845f0bbe16c44b58357127e251c4c6899b03b21a340f781e5131224c42d782310f121e4c4ba899b03de26244c6894b020e17842fe850b0e3125d634480810a3e0afc4ba89c902961f9c2e888fd0c461b5c2794975933607bc4c4845f0bbe0794498898d023216c41ab88fb0e320e844ce84b902a20b3c4ba88a8937720c45f18ba110722fdc5db8535181a2f346108bdf09062fcc3578c09195e3074661846519b2122c6768cab19fa32fc6888cd5108633ac42288571a7212646bc8849134a362c6bf870f119e216a4c0c40f06ba04640f289310742052c45480250bd624624b3c107074224c40f2835c92b7210c42b884512b51f9e4548035065a0b3c4ce83ed0f19002e4c782f7101e0be41798029061a0c2c16a8989139e002c497898c8017117c4c7830d13120b5417b880f0052002c040851912ce262c1ae898f137a252c20785df08be0b5418582f905e60794498896f0742056c44285eb1231002e0148d05131626344a5845f127e251c4c7830d1626262418582f7101e33c417c82f31a5e26044a5893d131a1ca45ea845f0b0a268437e89a319462fac65b8aeb1ada2f146718c1506ae26640ec84670b6230a408385e104e209942fe80e317322ebc5a6850b0a26002c23e8aff104e2eec201882b179e206c2028be3174220c45fb8bb7107230345e6853518422f7c2418bf30d5e30246578c1d1986119466c848b19da32ac67e8cbf1a2233544218ceb108a33e442b8d0d1a7212646bc88490e32103c1cc83a1056208b44988d1903ca348c0e58d37025e04b42998dbb0bd635dc6f387e6930307644c084f9020e26ec4c889d1081e0e8449881e506b927464c88107131a252c22f830b0232072c0f28931073a08c42118788939f273c497898c939f002448e8433131a271c4e58685010214644b342778d0a09dc33f49cb8d222602004c8e70011271e48e898d1166177c346898b0d0a1a1c28f85e1098224c40f2835c898310cc2d7896f046217ac19f84c0938712bc27989c18b3e14642c4498591ae22f24b3c4af065e1c244c287d90ece1e1c3fe803b0096262c08c82bd0056259c48c49bd9296263c2ef845f05aa0c2c17c82f31336079449885af12de08c43bf804b123222142f548fd931a174436886228e631f6411e87d08deb0bdc40788fd0dea08f439845df93221c3c46788f8884b08b41cc4423895e0c8639785110bfe284c1248423084a0c842ef49bb919e1bc446647e79b1a269238cc98d1332117c4cd81e512620e74118877f09d2130619584a78e061bea014c94d005225344c7831d061a26242928719131900a63cf84a70fce1304014892f131900a6014898c894f203c253892f1319129e4a6891d08662634253871906ae1b7c45989990102262c4c485b1136507ce207898a83cf079c0f989309373112c1d4839c9367127446a495b908e34e44d2895b1b1526be12d8255065126b64a6898f121a2474487898d05c600a418786df131126ae0c28187065126a62738782934f172c195435d83b204640e5423f931a144444d85ff047e0a242fc899f0c8a0d724d2cd950a46212c6d08db31265268e6a0880f1a852686631871118c924c61d489308053203c2534027881e0e6405383290052009c0af499b823207640e549999322233c2e984e483af07740eb899c8b8f171c2e244c19332130236fc94d0a4a1b7c4ccc2770d09265e18e830d0962139c4c449638d16258a4caca010ecd0c96347832f0d2218ac4078981130a0c943c44237810208dc15f832f0a6f1ff429b4993930a0cbc28887d510060b0c11849858e120a6c3ec4983931e262418684f501aa0ae424e80a70182009c2f54901931a1a444c08821120226224bcc4a70d1e18ac4bc49818d1e1a2c19786ef0e12234c46587d90fee267a11bc511046e1f52459c68d116517960c4898d06ae1a340ec86870bfa17942d8897c87b31c3c1ec497d931a14542898973015e0094027897c92d31c2415a87d31016202414d878911c2239c4cf494591c2239c30e4873931a07640558973015a01ac32d85d70bb2156e08c8872832726341ab8945032617942fe81d90ab614544b980af12d2009402785b112fb17ac19680a70f4d25ee285832a92f30cbc37782b50e12235c28a85130ece1f6401d87fd03b2046445480b30f56017c438497791c621ec44c4975806a0cb24b9c5150a2602aa074c5150155038e5948b2701c603a419649718b8a0caa4b4c98d12d125be11685ae92db09fc311496592ca26224b5c1f1081612824b4c991119e1c3c2e985c08fd71b5c31147198d0a1a3c346832f094a1c643f54967845a17aa4b2c1ef0175258e348899e92c33444693406780ce1e524afcd271a7125765a680f91695256e24c8d7892b307bc4abc12f038d2556023888492a7263c17b82e504a2092c2f54951895e0cbc38c8788929f173c1954945931a1a340c982650c45250e36c88bc92831c944718788927b374c2078dd49267201c4028391102a121c296881e876f0edc1964931874e2672492c1d90b6516963c8898b03b216cc4c484e70b121e0c10985a70b4a23844cf864511a61d8a489c68f065d24460f8899c921f096c12a85ea921b263c3cf89e305c9242e26b88d7120b1d8c5128764920726242738586920307642d948ff8d1e) (q (ReplayFast.packedGroup 6 0x262417286df0b0a252c22f800b0326177c4c7893f128e1e7c18689890dbe0c2c18182e5131616c40ec8357131a1a34013898d0d1a235c07485d111fa09bc01d85210c45009e1ae81190b8e2464006800f004a25f445485ff0296175401383ef027d171e4c581cb03ca246421782808b0b247421985e50bbd13062c28cff1a22256a140c5eb12de24c41f78496832707644c5800b05ca04640c9826d04de26342ef80e90d1a04fc07c86f483271d444c581d9131e002c4868119039607943cf830d13122c4c1858303196e0b946978ce3182a177c0c9898b1296117c2d8879f131e0c344c486df16260c2c181890d196e0b946b68d2f04be25bc6dd89310b8e379c34241938fce009413085df1b76262c4a5845f0b62076408c81cb03ca1b7c6828d6d19c630544c682810d1a25cc6f3865b0326171c12b851f126213023f3c5eb12311d464c7800b05ca1e7c181830b131607644a5845f0232072c0f28751004a098445f88cf11ae264445488d90296054409f83a106d2125c49847518ea2252c22f898b0f3e263c185830305ca097c4b788bf119e264449888d9092e10bc48c47518bd6246238cc119093d1bd64b985fe81d3263434685d10c46196c36a80e88d0b3414140404f815e02ac3d3804f06590a0649f894712962fac4c687290d1a0a022e3c42f092e23644624281931a0a0446b85d111fa188c30d85218dae13cc482428193422f541ab80e319461bf44c5893d0b0a30a45cc8d41178a2e1424f895d02ea10c427c847d17762e841408bcf176e35e45f18bcd09322fdc5ef8d39181a2fcc6938c21181234442418c1d0d5e1194657848b198632ac66c8cbf19da33546758cfe8503350437e89a1194630a45ea8bc508fa10e4413882b080a20c441c843117422ef45e78be317ee303461084830d5e32bc6618cd919da20ec41e8845109226946c58d7f119e350437e89a1194630a45ea8bc508fa10e4413882b080a20c441c843117422ef45e78be317ee303461084830d5e32bc6618cd919da20ec41e8845131a2bac38785d310b617fc14089730a262ebc01d8aff176e0f142908bcd17c233c45f98cfd1812344460e8d2708ca34e42458499195635e465f884919aa26946758d8d19f235dc68685331a4634da0bacbad02ea2eba27ccd1905a6346a24fc32d10e2100e01a88a884ef0e744ee83a0801709dc00589d503b2072c08c898a84ef0764330898a810f262403f80ba8017002c497898c8017002c4c782f7101e09dc00188f31322021c201898a8847121c40f440383b21982043c98f061213d4487891d129a252c117845f05720b0c02c8063135e0fa4043839c84ef09dc0ec866113150f5e22f845112390c965eb8bde84ef002c4c789ad061213d4487891d129608bc22f82b900b226bc0438399081a262a005c00b125e2632005c98f05ee203c17c82f304ee238c4c5840f001623cc3c88991121607641ae81190cc207c40f781e5131224c42738325131e0bcc17c88e3131607c40f2893102320764207845f046e25bc1d0878702960c7445484f5004a17ac48c4325923a10cc4b783a10bd6052c190400b9316002c0ec8660864300bc454427793160764330898f05ee203c17c82f3001623cc3c8899106ba07c40f781e51312139c3c28237124509963c8890a846f252c498823108be16ba005c00b125e2632005c26500160c744c782f7101e00a448e82770866263411b86851202262a13dc1ef03950996132892f131909964a5845f131e002c18e82f705f20bcc01482650dea264413d898b0b621fea13dc98f0052002c132898b1296117c18e82f702321bd4407898d064a08dc0ec899309f2072c0f789891406108c3c24265931e0c7427a82f7101e0be417982651296262c207845f0bbe16c418e896b0ee623841ab898d03b21a3445880a71302235c47e85d10ec6188c2ff803b0dae127c2808819131109c636c85c684cb262c4c6868d131e0bdc0ec8dd50bbe0d5c4a5845f063a13d467882f905e63414697811912d616c44cd81ef03ca26245898931140620642d782310f0a1e4c3c7826501021eac13883d70742052c38c87e684e3263c17982f9101e177c22f85b1133607943c98321118909961ab894b08be177c2d880e303b230a44c6868d0e522f542c289a10dfa268c6518beb196e2bac6b68bc519c630543448b9904f6178413882650bfa259c5d78b4d0a16144c1eb882508fa130457f8dbb104e2eec6f3840310562f3c40d840513751c6647e85d10fd61402190c93111b21d443ec82d105a6267443883fb0f19002e014800b12ea0c84497898c8643262c4c7802900161c6437a89911296117c17b82f905e616c43fd894b08be263c014800b0e321bd44c885b105ee203c4c8894b08be263411b8979132613e43c48321095d25d60048975125e26324c1c9df073d1a5e5ff8697180125d64c782f7101e2474219898d04ee08dc4e5868484ef2474219898f05f20bcc1ab82770102262c4c1896b138d16ee68c85bb1a351fee4c6840f12d6203c11b897909f2041c1d0893103ca0d72013c40f0742009c0f289308477090c11d87d48e33262c4c784f50e32252c20788e108be177c2d8896b06ae203c17c82f3131a076434688b1014e08c44b3868901020afc4c08975131a1a3449f89470ba223f431186d70a0213cc3fd879b0ae2) (ReplayFast.packedGroup 6 0x225e28888030f9d225644b8895065d103e2078401117d21fe0b6887e8977262428c86010cfe13a425d47a78f521e9c05949459296248a481c40f08022312480cb29019e2c9a47fc9910ba61c142e048f5845e0c241614893805e00aa385c991065e224c38582db0ed123c64a6891c916b253422f82c2911f146447f488d8b32166c4cf487391e2261a427c9890b2a14642c847118e22144c3e84827940e1f6236fc695140a1b7a2f1c989065e139c2f147fb9312165428c858c8fef0c2418e84af132e22623f5c40107c11f9e0ae815b07411e963b3876909b6236409f478f93220dec1bc813712610ec628f83b08ea326442ef88cf11e60e5a38bc9870daa136427846f5928e002236fc98d0d1a223a34ac98d0d1a174c3114691931604143c387890096103c0af46858da61b6c27945c391a6170a310c98b008e262c2068105025a057a30fc6dd0232072a30bc65904fa19722f2c22b042d16964c484e70b491756019802a8b8f26342fe88f48b4b262429285048b4301cc033459f8892110c220456b8b42167c4cf455d83b204940e54551931e0964260c30905c51236273898b03de26221e0c3990742089c04a832c872f12bc197870b0ed10dbe4a588b286cf26543b442b388a61102158c1eb12ad002e0ec800a85030acc15885ae8473368c42a8933046736cc291400b801619844c54193847208cc2c4400b801627541ae898a8017002c497898c81d336746d7402981fa0eb4270402797fe1a54600400b9316263c005879f06160c0c0c9890d063a0b940148953123a0a0401388d904de235c074428b82a222a2140c02912a624744c7800b05ca093c3cf830d13120c2c1818193121a0c74136826f004e03a414588e1127e251c4c68973047e1a3c345866f0c8a0a0419787090fb61fdc24d8500851703a44c688bf06ce1454288850b0a4202ac25786d90aba1e24145876a86cf24fc4c6823f0d1e1a2c315878309ce25a4197429d931a1a3c288823e8503262427385050b8d03a64a5845f06ba04640f280e9081e15aa014c98d131e00a446b835d03ca04640c988d900161e7c186898906160c0c18e890d05ca009c2d282811232103c21784330ad6125c01289310bc90a060f280e9123a10a421784330f12125c1188237926216ba074c1e50232117c2d8836f028a03dc38c8351095e1e241188237098216ba014c98f00161e7c1868989131a009c0748029053a002c0748029004e24fc140429d8852263414089050d220a72140c98d0502135c14e862b12890a064738280853b00ec4b9823f931a196c509865c80532634074898f00161e7c186890d004e16944c48193063a0b9401480e9004e251c49f823f00760a0211fc98f001624343cf831d061a009c0748947131a26244b9849b047d00a648e818f032210cc43185b1117e10a43c1878909ce08c401485af075a241430b861b12fa1962140c98d120a126c25784f30da21cba11fc23f14261cbc32e84af053a2414485861f0f4a187211fc98d12e624fc4a389890aa208fc32c865b035206e43c586210c3a0a743d240e9931e002c3cf890d131a009c2d2830d06160c0c0c982e506ba04640f280e9081e0a0420788e703ca046418e893f08be15ac01d8025072e17544824281923a10bc219856b004a0a02074cce3131e002c486898d03261e7c186811906ba0d9c6bf80270b4a262418e86850b0a263c3cf830d16262bac4ae83b306ba243465b831d05ca34bc4a6845f1a0a16c41b783c101d2379a1e0c119115200ec37e8ca3182a30a45f5898d0e522f545e2895d02ea2094413882b080a2e1421883df17762f3c5f18bf7181a3084241871710721eec5db8bcd17be2fcc6048c1d08ca12346578cc319b233b441d893d1a8235b44c686fd19462684482848b095e18ac65585110cb632fc07c8cd5028a33ac1f383c08d0b247421985b106de22a401d8429120915ae454814b074224c41f7813f09830da424b4429895e18ac2b543c19b7613021b7c14b02a221c41cc8351046212bc3c443679246263c00583c111ce26341b385d70f3e009c186831d127e1c3c1b7803b047e202c28b43c1931e002c17280e912310ece1e083b308510dbe4a3898d0bae1c3c4b9855110b612b432d878b111618721b3c98d131e002c3cf830d06160c0c0c9890d05ca0d7401385a50d0a248c20788e703ca046418e893f08be0d9c01d8025072e17541b7884f0ec91a160748918872f0e5c49889190bcb25bc2f5436f863a08fa1b3c8a906ce052c1b783a086cf22a409f814b02a20d9c1d0423f920a12bc3c7823e832707640c98661131515464c6898912e617fc32c868f0cde0cbc48184e70aa2171e2c485a90159064e0c989d50b8e04644c545c783b2072a0c9c991032624b44c641938326248a2d2c30d13120c744bb88b5132d148601d84d90155064e4c581d9131e002c1728991119e13942ec898d0bae173c387876d0b8e179448c840f06ba26344a3893f119e002c486879f063a254c0c9866f0c5616944a241938232252c22f898f0f3e0c344c482e512a6064c1d08399077a08b411885eb111a0cfc012832b0a4221ca2f2c0e9123117564c487751385171e4c885df125a26322c2c44d00760f12290c51f084d064e083814b0d12051c28c803b095e2412074c18f0322218c46240279316263c005879f061a)))) (q (q (ReplayFast.packedGroup 6 0x168c2d4832e85df0bbc17c82f313391e864c887a1144e1e02530c5490a960caa52fc17302de267250cc8c5143222ea52ec47f025e074a022c989061a0112527c45b081a08bc4f6839a8c5b263449786d50c7e293a314c6290c5a1962528cb850f762edc5dc8175172e1eca524c1d90aa7154c0e54a338c2e0cba511c4c90dce150c35f4a219a4634943918d050fe12766152898e8e1b1c343e949bd93661bea4cbc9870a1e16542b449439b5e1af2490c92b108d20b64688942905320b44148bff18022fdc4ec8bea9093264449685c0908f2464511892090232c4c57583b2853f263c14f89c68e3b2624151830d01aa1c7232bc6571021122e32b884688cb1194245447d88fa2eea1efc3df1779204640888488d5f20446c644938d5e26842498cb493071abc65846dd8d5e32ba24ccd3b0931078e4c686dd03c6261a2f2c1a11491005600a85e4911322244c6497f901a29424a9c7af14411b2e36386ca8fcf1cf44de46df931e0c2412382ea82bb1b7c4c6415b82b605744c187e68c3f1b1c30f48af8e8a129a449c309132d21964eb89528fd3117c3f4463b88f622ba275c63b0a162192229c45309d51ade02188928bf736a46d585fb1465086e19a829f045a086a301c6390b96180c2e241278c6e049c35b81c680d314544bf80688f77206c3dd44b783ea1b9c25b4a5b8e1e233c3b04a59868e0d241944a578c7a246252ac217065129462898a5094a713543b34a518e1e24e43ed4a4f8b961962336c98d0a261b543364a4d9a721262524ca4913210fce1f984968bcb0d3c2f248f18f5e24bc31a88f094971ebc5104a4990f2174c3d04a478b9e171249bc9370ebd0ace0c482b2944324bc31a8a2081cf2634073865891db1c3c47649b5931202fc4da80c0908b211442348938236224a522c481091215fc0ba8b9693a3348c299c9d11a6e14ca05ec989009202f2521c6e70d7d2906010801f16522c9c07180d3130e16744c4495f9a22257c24c46fb8e0e1bea4f3cccb13ce33323fac7f5092928fe30688ba943b1cfc46c88c4927724ec4c645f7931207b405f41238242048c19440b18162261a073ca1d0bed038649880e101ce0fa251ec0ef065928ee5f5872917e630221cfc401073e277c51448a3930e2bfc45146678cce262a38ac0830f55035e1cc80d707411a5e4c6868d047d0e1e607871517d62fca1c2c385070e0ae2013c0270d2e0cba519c3bb13391a7e5ff869f180106060ec814082fb05f40c0899c946301ec3ca4a2f9022362a516c6c911b61d7a515c401073128a620083a0944b02042814a21929a248a50fc07f057d286e36385130ac5285e44a80030659285631e892f1245284e323894b1245283600182cd065928260808398940f24bc32c4165931605944da8166940b235c4634a0183ea1a1a4fec1f702bd1b2e4c386cb006a02b24fdc0f90285176636286cb0281105620a805f017503e607c85d9132127e64fa804501aa0cb24fbc6fd19a911862298461123d0b663b4821505b20cba48bc94b122d27d64c480c700ea02fa4f9c0ab00d602b20c1c47f0ab905ee5d68baf02f6060c19649ef863227ae03f82b88bbb16542ee408f827e023c0a049e39312162c505858e8197032c066899c93bb03d4196499b9b2a212c40383911b4236cc40288150a5a2572499c123027d228e1d9846312022c4a303c54b0c0e13a4451482788f6219a1dbc98b01fa05b40b2435786ae0cba045c3990746022c1db4711925e1c423e9c8270fa508e6499844d047124ce4c8844d1b4621544cd8932886316145cc898b170a05d42188ba1176d269622689a48df3268c6b783c51342161437c48459346211224acd6f13461252400c44d10011a762c28d6f13460f144d0869d1b3d14ce4d185329037161440d46ab93421aaa21bc58513420f1421b8cc08917268424546af93421aba418c9a1106111f62c2847c93b7161421843c3878a16141e143df8b0a0f7a242c58513420f1424247e1878a16144d087e08f8316141e287c08b5716141e285aa89230f142c289a10922339a3dcc3c50b0a1ee22f7c585078a17ba244c585078a1222240c585078a1202231c585078a118a1d9c585078a0eca294c585078a14a45fa46738b0a26841e28672900f11344034555889a155240bc44d102d1af622686bc900b113440248499ade2122423cd6f108d12664d184988caf268c69f865693a335bc6bb48119ade35e222cc5450a8e0caa189c8110ebd07ee22c83fd062607ec23884a0939f040c3cb49cb86520a8c11682b880a304fc02881448d470cac4d987030fa11a7e351869f065d271e18484f493870764092813e816302c44d880ae937b1c8425349bb8fa628943ea49b38f6a1edc19542c7858e0b3c4ce45158a2a26324d6c24b04a20ca2372c6e5131d1676594859d164d266e6d98db50b7e36546ce4995931607ac4c9c10502cd26061c888150a5a25724bec681143a19fa4bcc4c9117525de39e8741065518de31b898c92eb235c4a146838d1e1464341496988f617b249ec98f049e0bdc27ec4fd05cd209646788c488731614412843902ea2e5a21cc47d087116165a58585169603e45a64585932217645a6444d927a262a1e2c3c50b0a261c26d844c92cf204c4c3495d9c22104a4adc1ef06b904ee1cc839d027624c21ffc12507fe0f824abc1231125) (q (ReplayFast.packedGroup 6 0x212c5178da11b6620144c040dd81ba2672160c2c700e60b02089c44902260b0a2f7c5ef0d552c3603d80ba957312bc55c4b0b89aa1d8a584c8e3104913f627e898e960f36a444a8daa944333ec6868cf114412c160ef81409607179c5234b0180ea26d2204ca61065613a42044af58cba196c0f189a48beb1824502418b8e1e233c57a40ff831603fa26fc5f50969081610284de95f724bc461423d85ee233c49c88cd0e56142c550823c95f3264438788cf1272170257bc94914292bd62e9885a8faf1f5c3f24a5785420bdc43747d3925e295a37fc4a50dfe1f4a579cbff0d263002555c889065d27a66788aaa85cf204c4f482e6940b1cfc5024acd87020df449d8acc95e31c3c3e74aeb95d62632577c2a1131d2bb606580c295d724e42eb80e68427084c2544ae9931a144c1e94ae78a260f1e49c83c69027204c1724ae5895e1daa2f1c31d061a178a173c81305cd1c7e383871e9287212c517894295c71af44c045f98a2617e2570c4db15bf2034387876092bb1554399895c95bb13e41968adb9a320b3468d47fb919e1cfc46345e38ff6178a4a1cda11b0e36cc6ce89431301283668c8d1b09f228342dd43b18a120ec256cc70f0fa106e60dc81b30bba164450187fa9573241426a86ee956b24bc4c6429b8e121e1414d87da8f0720643c149c793b2271a11dc2b504760cba351c80d0d4516362c6832e8c8318fc32086a291df263447787d5056a0de41c082d301f20fa432d8003122529ae56c87e494d334641648d1a948b08342b049a581f20512246c4af09191e163c28a030f11268e200898a839f07540f281ce914f13a445346338c660ec24d0c799065d266e0ea81e503950f1667883c492bb0e442968422902b205429647e1888611144ce44918922263a34ccab515d62bf44c38989162616743f045859572257224acab515d629121e2ca6915d62ad4535849513420f142c286991a651ec655c899a84732ae411c46f99572269233acab515d629a453586f8889b29a455a8aeb14d611342c28d6f134626841e287b10ce91a765348ab515d629ac34e47e594d21f9221bcab515d629ac21b483b94d220ea29aca690a690f0e57583c295b32bac55a87e08f832bac55a87c08b572bac55a85aa8f732bac3dc45ef95d62ad42f7448995d62ad424443b395d60eca2bfcab50afd14a655a8aeb0a5110e655a843917a22fa2339ca69156a2bac535867287232ae41c8452d957214b256bca6919d52b5655a8bce95a72ad45e64a7794d233b238dc80d09b6158a2fcc80d11dd163638d889914061e122b3c5670b1913ce1ea8a76896b17e425a84f295a3150c2ee856c956f0ad455b44f7856a13da187c30f09e9244e34689128f2f03cc3cb4a778cba197c49d8a76959f00cc5434acd81f21962248c30d0a5d121655a8a6915d612143f289e70921260655c881713012b2e4d5886a912b0ef41a888949593001c4ce4ac798162f5c3df455f8abe1d82562c8d90281005e22e80169587173c42444e3956a2bac3dc81750afd133627184cc95831efc3e3c7c708c92aee01c8aba957f236445e4abd925a295a55dc0f3147b0fc409f4317919e22f215ec22d0579015604180551479025618b84a081270254049814693cf279c65b4ab99bf2117c6fd438797f20e1a251c4a913fe128a4b6c28312d913de329873b0ac6084c27b49a7823e262a267c4cf134d2ade32c84f70cb903fe07980fe956b2f0c31b8bc49567263c17b82e480a7014c1964ab1861a2622557ca2f1b412ab63e686aa95571fc43fa49bf858226fc1614aa983da07324f2c98f05d627943cf48a390e203dc0a1448195d6262458a89010901118e5758463114529ee5f08bf314f52a9e36e8cc2954b203428987ce954719143b44aa18e8a1d1c1954a9f865201f415c4a9d9322233c3b6446388c60ecc2ce8b1494130d3c1178a0885a701d41694933805e24ca54dc92f0c6a0f5a110c2cd0ffa088254cc03b00721d9a4f5c45d13d51a7e66c864f199633343d18cab0f321a7c54bc46518123072169c2d30f552a562998d86952701c41964a9181f204fa519c72d14652a3e081853e88cb29ac23246ab94d61aaa241ca6b090520be535882e880b29ac202448594d612123f0ca6b0fc112465358490951b24bc3e8435788ba01dc15e422186ae0cb210bc221042d2a2e47188c48c5b2634289862c951307ac0e34a87808600aa046c22f062a02341cc4a8580fe17da1d2c10507492a0e161806305712a06228845f123d1236258848d113129fe4c3880d09b2158a53ec92f0f5e246a500c5430d8e1afa4aeccf91a26210c422884b100e0e444ae852d102a20146d98da1145e293469388570e463412192cc0d070e1ca419247cb931a18ac32f45538396154c50047c9895e1bbc26b8904847b08f43e587c905b10ef61de83bf06591e8e66587a3199929ee6058bd50f7d285e1df8a1694f30e3c6ca4a7781f20de250bc3bd142d29d604683a28fdf078c32c470d8fde1c3200bc1051455004600b8011054d29ce08384b894e318fc320832a94df179c2e248c38c6a25121e4c1f30792230a536c1070bce262c20683988b6f261c2db84d50ac129ae61581e318510f7e1ef8b99174129a667189d919c1299e6d483af1b5529964c6892d0cb1298e2a388a68b53263431e892f0a2603e436386588b47) (ReplayFast.packedGroup 6 0x263409b82a10a8a013c4c580a713220a84228846b08560dec57d838d00b9029e0f0873f08160fec4c4830d08a22bec02e8231071a22bc1bd8443019626d403a810f134e132428580a6821f103c46c85b90ad101762d8840b13920fec4c4830d0d4226e41ce8b3f01960e2c01a803f00ba030c08781e902751ff65348ac90be10d8e1b183690f9705144d88142809f013c0f98734886310c456947458076241209cca5115a5013e09b898b081a102c4e489a7131e0df45a189910e8a0784150854508a226340f9851f099204e428a8513026e262c1be898f054215145a1899108a213243f385b10e06102c4e489a703c21cfc0f988af143a08c42dc89b9167e07643538181028a013c45f803b01f2203c3e587668273262c4c8873f0fce16c44c6892f115e23144558a1d124608c438988d3128e26e459f8af50c56258c09c89128e8b11ec4c7470999ae2b5a2a2c1f306662644467873f11890df609b898d0fa6263409b863d131e0a84228898d026e2d0c4c88811130e2034363851303e61d144c4830d125e16a432c865d0e120df446c8a8d09ee1c0c2a2873f09922302384c38d07161a840018a330e121ff43ed4745930e20344c686c70a26150c439851f09462adc2d48a230e8a2c7a477c9870072076405648d5893a26d245fc0390542076423d8865169d21be150847b16311be651786f88a5b24c4296481186661f4a211c5551b2a0e44211412183b2048455d478f99562d123c1c7291811190612187da856b263415a86410c2e2aaa3c0c98b173205d4242473391a61b6c189456983b204642d8849e8593089c350429b8bba18442b44137931a04dc31a892f1231079e408846312b62bf20a8cd87100a36742aa8daf07222c5a09bc98f08f60a844c6873f026e261c0ec898b023219841ae8637032207d40a8800b06660d3c4c8802f119e1c3c49c8b5a826f263c150847b0f020a6c4c4830d059218dc39f81f3085e04dc1c6837b104904de4c6892f101a144c39f84510d422a0c2fc899106f60fa4001879f02160ad44778a3311b204dc0f188bf03ce269c0e542c9839a07bc4c5429b931e1ccc3c0898d0a261cfc0f98633053618dc0c78191059208c41c6822d0f0a0ca4315833f085e22bc2ff894f06f50b260f9898d08a2263c150873305921e0414d898b0232102c4e483fb0c6e2034289873f08f616bc4cd892f085e23544dc85f90f060c74181899d07de0de407c85ff056a18ac4374783931a24bc3cf82c30716042c00182b50f1e244c3c148d5931a17e44c8486f9352244a14dc98d0a26203439f847b03e624bc31a898b02321b3433081e309e2197426a862b0536244a3c1c0f90bfd1e064c683330bf2264205cc30d01720ae2282c31d0a091cce206898a8a5b1f841bd44239636108a1cac55510020e44399848f0a5a104a1c9c0f90f010b263c182c9124a262a164c39508a2263c150878308f61a841c78393131a261c289880d0592261c2fc898c859326441bd893b0faa0b244c583fb081604644cd87e08f07263c23d82a1072a0e3c1c989890e7e262c1fd840b02321e0c0ec86cd096e18dc0054783931a0a8423d898b023211444c38513101a1e0c4c685f9130d1e0e4c8837b0886111449d87d5085e073c4ce830305920b0a1bdc37b13210e060a089fb16050dee1c089c506f5140e11887848273139c3c140a793120c340f082a103b21aec0f78a250a061bb40a98043010222a42f588d50136032c4378139014e0ae20f0c3ef088a0782512c9650d7628925b3c1ef03a5078617c81e1092d2d96064817100b9147e28f84ea81bb1c243c5876681b7036c06e4b638c1a132455084a6956f24ec55b44b5931a12d4342865c96c311ec497891896bf0c24487852e8f9b282c1dc428b84ae0caa0d8c11903620a2a20dc41b13111aae3e686aa96bb00142d14b5b9152051c07c85c096b32bf44c38b8513122c4c2ce849481ff045c07f4b57861a0baa5aac30d143d02ae03f81f70175015e02b80aa96a70c343cf4b0582de2c125a8c6af1b412d3e4d3898b115205440e94b4d8a862ac437244218096108258ccb19131d2d2e01c835d02a206023e6cb1d0f992c0e0f180e693e318c4581437786fa27c41bb49a1999633343d189a093c7139c4f142138426158a5a4c81108c6249457e4b31970a262c5cc817516612d1e0ec8a3c93ef27dc56b4b45997e2cca576caed13112d0e0f9873f10492d060178328967f21c452f830315052cae1868b2a967b346468d8b3b85920b444ce4a3d807228f2072c0e501c10e2e1c6838b075a277259ccc2109052cde5db8ad2910726b44414a9f85462a7a00ac2a7002a0ca259ac30305e61e7a599ccd515ad106e0fb841a96631ecc2bf4b2f931e0a84260c4c1131d2cb601d80390ec105f668c8d1b15ba0b44164817c965701ec15c4ab9901a2ae2584c73f16112c9618686e4964710244c44b218afe2f8258fc825118a23641bc4b1d8afe1efa58dcd9d0a5a36bc40087328443346468d84f904412c6618686e4837314640dc4b1788462004401c7330a590886401822096231efc5564ad992562b6254ec70f15392b1e5f08beb14762fcc56345f39a1a2742111c2c3057e088c2f94b0f9256248a232cc1d08c927761618a8313b908a611482b893032bf44c38989162616743e044499a22210c42b8845149a))) (q (ReplayFast.packedGroup 6 0x1ffc08744238666263c23d811903c2239459a852c8517263c157898b08160fec4c7847b0232266c372830315c9049e4c58239131a1034200898f08f62c9402789910666265c4c3828b03de049c30f873f130e20344c68513131a24bc4448617137612bc3ee8788851726344c58239081a2c944c88333132e261c2898afd0802013c3918d7f182a05d45c28b490f762cdc5f589db07be2f945fb832516722f545ef8a3b08ca260c21c8829092632dc66188330e52263c23d8d2f13122c4c5ac881d0a0e167453b8b99195a1a643278cbf0e121f9441d89b919f620fc68988451a4e2934517828b05422c7a145c9910a4621444c58401009e1c8c6bf898d0e522f546dd840d196e05d45f58b8519461cfc37e86731a4614cc6c38da31b6618d4402828b08451e263ef8788963f262c592840b07f6263c23d811913361b941818ae593220fc4199847b0fc214b417a81db092d265e4c7847b023207644ad86cd06ba262431b818f096e06c4017873f0556002a4c0c9810891250639f88248eff261c4c887b5146e177c1c5870f101a095c4d986110402265c5724449955a1ca44c642398472262c200873f104908e660a898b02ea2e144ed894117322e8459b8beb07be2f945fb8325167226345ea8bdf147611944c18bf30c6a10e441484930f5e34144ec8a371bce34bc4c789911afe10342008523196e36ec6618833047211b45b38d95089229dc598846315fa2c7c65186fd19561a7c5a94449995a193c65f883b0efe112258fc3f1182a05d45c289db17322e8459b8beb07be2f945fb8325167226345ea8bdf147611944c184391052124c2068cb7198620cc2008dbb0a46102c1fd86351a0a04640ec803905ee2d1c58f897301f217fc347868d1342336441d883d108a1ec45178a4d1a4e344467889b0847330544c58175170a276c5cc8ba1166e2fac1ef8be517ee0c9459c898d17aa2f7c51d8465130610e44148493081a32dc6618833080236ec4c885231afe18d43948de71a5e079c5988a77195a193c65f883b04720fc458c8b4b0d321c242248d951296247a11ccca30cca2dc44dc8a211a2214cc42188571b0e21145268a2f047125064c68635125e24621c7c98d0f820e3a3bfc6fd16651c960f185b2871f1ca4556428b932226344788333071e1c944a087e706f61dfc315893b040e0a2c32d47e58dfa1f925a5c1191695049e0f781268fdf22a44fd87ee96fb261c0f185130cb12dee23f898e96f31c3c3b0476b8e1e1daa5bbc9c903992dd64c7847b10ca1b325b9c19103992dc665b86fd0fad2dbe4c782f3060a1e7a3fec98f10c61242168cd1b05a21ff25b6c2f312612dae40684d10a2d1b7e17b86de96a732fc41d8b5296d32f7c51d4b67929625a25afc7ad06512d7639f8ab896a72ccc2244a7797d629da5a7c5190d11123e2478412818301d40604b4d9316100259fc5eb15a92cee12f8a1e964f263434686310b92196a581cb03131913ce28986c709e5100e56e817d08052c965a1898b08011d762e9875c8fb30a843ec4b1f9a32346c27c8adb1676077c43f849e943f17ac36648cd8e521f1a3ecc30d143d1cc64c488cd0a890b6639882d90fb12c6e0c8818f10c528c65188862913312bc44c84e709611b0e36184a8962f04945244b119306330a586cd2509312c0e28986c70c2d2a4654885c48b5b2ca42d68b2695eb143c3f987da943f115450f4ae78bd607640e94ad78c5e244c32f47bd8f7a1e0a40fc62f1226198a243c487103d1f464fd86588a1314243e8479d947611921cec987101a13441ce451d8a2214743ce4639931a18e43638ae695ab076408c8b6695a70ecc3d94acf99862b2666c89b08ff336246ce8db5100a155424387f9103d2aee2f586ec9557244c32d4aa9931a18e41e34a8d8c5e280253bc98d17aa1ca458847f9900620046d78db10a4635f43fc4a699946199252bcd231b4214cc3574a55816602b428a88cc889326e4224452d8a5a2642528cd131a4d289601f83e894371adc52a4a09846216ba332c6b50dfa2cca1cacdaf072914be332866289ef263c184852e8027194427b400f8026003c50449c9931e275c5af41b9837226224dec197033e26f2453c7410a82229a417c98f08fe24f2249c82f092510162028492906320bc41849c5880a20c2247c391091d121e1c88486907729dc41d49b994ee33fa4d8ca7719f911f623e8ad487bf0f7c56a44839846120a4d3cbb915a50a6e14d898692bb0a845a64937964a263a460c47b14ad21f631b887c90df2d4c4c747ad961a262238fc7ad0e3d1c6e38d89868bcb0fac46c83e70a62145a0d9c1b30bc918ce198811d07ce1faa131c74304c5065631b8194868721bc4c740ff868603fa0f0c46b03c1141e28386328947128c4c343c991b20f22303c7410c0d22be3da88ae917f08d4257437786ee2642065c989019602fa440cb29164e2d7407146db84a21b6a1e3c3c7131921ce08d811706511b6e08d8ace8d3722046d545b98c5e1afa2a2c98f05422d4a28dcc090f8d07b60c481ed0dd910ae34d832e873b286c4c3438b9322233c38785c086fb146c3ce4137901a234c09b413b8afe1ef209bc6db126d017623d805c821f36cc6d7880510022572053ca2f1b0e36846ce8db31b5e20141ca405d83122aa2027c98d026e1f4c09b898d0c7a263c1be8b431322) (q (ReplayFast.packedGroup 6 0x12bc39f84b080d7261c2a1854712ba2c5c4c4849104be09844c685eb0d9e28540ed89b306962c04518810d00d601a2037c98f08f2124458d8ad480d30bf4034806f06010cee194833b0f2d1c7602f871c829305b407b8148897f171425f89a493531e444d444a792ee129a5a6c8e3117505fe0cb817f1697238c4bc4b0f971626423a4c94d161d1c7e3a4871e961f1ebc587467f820e041433f4af78a860bcc4c343b780960eda238c47115ed264e4c5840113252c5e2a18ab113c92bde18584a0844711541114ad781ee05b43e549d393661f4a4bdc11d0fd524de4c782a3126d1dfe0f186c7039111f623e8bad07be276c5c289d3175d0bf640782fc883f261c01d841e81230614048427f842a09fa391c2f712f5195639f877e8c63191c391452f8c6214ba009c65500252336466898c91070a8c4414a238c8e288a3d2c3670f4909c62648b8083330664138448989122d320d4c1a103511ff623c87fc8ba706ec2e94a9395ae26320c5c939031516662cc89868e8f05fc3a34a8d87ce2d2a51ccb531315273e12c8b588df7276437d43a5881a0e92384c709130d0bce179898e92ab1b9c54649298f5e2bda46fc91f14722462154c2a9032216821ddc8df077516262c489888fcf096c4aa47338f6a1f9a37cc9290e650ba617d82e88ab7261c07c85d703b227cc2ad46c38eb2328a2ccc5990d8512f64c88d7f0df10ac60f988e308ba12f20d5c9ab056104ce4c481f70089040e22e85b0812304cc1a48103139e06ac06b8091152501164c4807f0089298e23f8b1682bb2634496815c8bc3298c4c640e5931607bc0b140e181c2039406f83e887ff0cc423f825907fd09c62f08270974b18cc4c84a638a1a1cb23a3c7470992298a031c08500c606aa5d1c23107352e7e0b3804d02bd27364e68160930b18244c2430f861e263a5cec30d131d2e6e21e86cc94eb29d41cc44c388ee263a112c225065908764c8832d043a130a053cd0510ae29346ca8d7f145e36844c888550a46029a3c1c78313192d365a684649127200c3ff889310012e5e42580a6972b145432c47bd865a0fa43de4b939a4a14ca503ca0713192e460b18b8f931621c419680fd02c92e3608281f703552e2e2eb8848970f04745c34b5382da03ec0b340c19312031c060497d82da05c4438822716a525b6373897c8ac7226c4b6832e8107078c0ec856280b701b402d82be80bf020c02f82be8933262c08c8498906b206c4c58b99174220d25c4cbdf17f20c925c3c3e710fd2e0e4c88b7b0f6a1edc26488cf0c4d2e062ed840896ff0c241178a82953b2a744c84b598e860c5a312c0f903c600ec312813e96a727742d74b4d88c6206c5d08b3717c214a43c1898c868f08b41a38016969723642724b3b845a27aa59ac98f13b20bdc37d475d932226344b6875c95eb203457a4b258b4221c258fc171006a2d6a4bdc80f05b10b461688d188edb0a8c17146ef8b9e25ea13fc5c10eda09fc3774b0193120c34431807b1369294e3c88a52835306a426a8ad0919b16ac4664ae59312031c580409d813a027c09f496799462dc217dc2fb12cd245e1a28a2a811f191c48b40539152023c0294a8993562a22567c8a10b5d2aee236847513392a5639f88d907ce2a2a52bc98d125a196a37dc98f061a27921ffc3e707fd158655086fb065508961f482250745011e4c3880d09b21582020c3090082011c15189dc946b24ac48c46cf83de2aea2abc73f0aad16e637385b88933297c0b343bb8d9e0eea0fcc1f9093124460f289109453258c34348ed901a23b20ebc1d703a5249e2e88ad68b1f1af46918a9501d10e9622e83a48b13163c5088588874b08bc1d245cd932223742e684e48ebf04bc23f83e08777202c3af43b587760ed44ce475f924e1d7a449c5231b5d03a66ca852301d120d60ba8b36811b114404647bd81fa28a224cc44f0129003e228800e84ef03f41d68276814f341451088570a661264053469b8d3636a23d1c79111251e665ea8bdf0f7a2632104c20904ae26ca013ccb7107220d46658ccd0f46330c3cc86dd004e265e60484828a5f24e42e7852f148d157e406855e9107220c1944889860624c23f2c9050f222c1a3efcd0d14ad1f7636e8ace837306e45ae47898d4e22ea2e9c1a10ba6207a087c73f021d1c8e3db8a228a5b26240f787ac821f07cc0878b4d0d3214b21cec9870a8e0e72384c03905ee02b234cc7b70f6a132445d46738f6e1ed426487348a5b2d344c6804f14950bce179830313c913ce279898c8a0f2dac4d944818c8e252c48f4279930e2bfc240426f84de09e4175410f9316100408787348847076436686370aa50a2e00d828a87f728d4552438d84c22cea145c019003a127a11cccd91075043e4c58401021e264439f8824821f043c4c584010e7e2092093ccf10fe1043e09387af131610345f58175170a08e45a487bb166e2f545ef8bf3182a26344ed83df17ca2fdc1928b39147611944c18cb71986049c1458ca30d3e32ac21c8829092620cc41d8d7f0666148c4c782af0802102c1fd847b1a5e046468284510846043c0f785b3061a266c0e681db0f3e14b408582c3071a10bc1bd410f95fa261c37e8cb7197e2ccc4dc8d111086211442b8a4d145e2144651898d0e522f546dd8beb170a26245898b590b3a29dc5b88a210a662e646c383c51b46) (ReplayFast.packedGroup 6 0x1c3c42d898f03560bec3da82f706a61f3c28b84d309ae29c443c824314ad072e02389890c2a0c4a0d5c27b131e27642eb892d060a2374387885b10ea0cec0f186c50dae1b4443784fd0f3e1d0c130825f063a12b443c83e30f6a1edc404852b131604bc0d58859039607d425d43e38a2e134c30d89f113650cee13d830511ba24b42eb870f10b60d4c19d43138626263a1a9c70f11ba14443e2887909ae145a19dc5d710b22992189c04715620c4a182c9d9131e093c172427b860a20bc4c3827b131219b441789870f6a1edc538863f067e04aa182c6350e1e23742eb898b060a134c3a08517120a1f143158a56808f261c47586d50a26283c02343058e1e23742eb892d1366173442d8331075e29cc1cf427b860a2dec4c789d9061a2c6427a874311da261c4c581d9025e09ea182cb7b131e27642eb892d0c7a1b14182833b131221bc59a841705f61d0c46e870f095a0d9c42d878b0ac50cee3db87b5114a18f42eb892d11ba1c3c30384e510b625c419883af020e0e7c4c54305860a261a189c98711da1d0c27a43058c7a19b2180c913094a147419742fd90f622cc214858c82d3262c0b389b702d10b3e4c782a110c90ace3238a42855f17ac22042ad83120aae4c68bd516d107760ee849684fb263449785130cb909364c68bd503a907ee286810883ab2fac3948ac0826f1ed451a4109931a0f5426f893511b60c4a078c92d11bd01e6349846880db098412f810910c501ae47088e712c5011603c806b01e218cc3a181250662011420086b90d521acc09b898f049e096412f8261194607542a1854b130e2bfc0ec82a500522bdc3d78a3713663414540834b10c62634397806d0bd60aa40e984410ad207940f8860303f61f82036cde70bda01b410f8b130ad207bc2bb85790afa0c34437807b08e21fa415f82f90f0e0b3c24c84af020e119a036c7290dfa32dc231881b07be10e435c8a810b62038c41a8be510522fac5fb8325106220e469785231b2a1aa435d8bd517be28ec24186dd1986336441d806d1afe087c5c28569092a13e43df883d0f8e2114655884b197e2ccc4dc8d111a4e29345178da11b662b8c0748d870a66348c6868cf119f1087e30185cb0cd6197a0fdc10711f5075603c806b01e218cc09b898903de263c130833108021ae41528029061a1ebc51b87b503aa26244c7830d03de2b940d98a8083ab261c22c8a810696218c580807b0e3906ce1988401005206cc4c44137931e01e41f3812500d603c4319833108021ae435d825f04c204dc2a18549130e22dc0ec898d0fa60a842f581e10b3e110417981d303ca07c43f0893114be23ec1d18107046212fc2538a60826f01e403580f10c66093c09b8989061a07bc198840100522b944c68a9b036504de4c686b9130e20342a386a9125e144c09b8a150e5a185c32e82b5128e2d742db88cb12c506ce2d887bd093a044601f80c28213040419d40f188fe263a03cc07908fe263a03cc0f1132224844c782a100f1035e13086b680f303c44c886b90d5201e44c8870f119e263449c80d70b9e170206bc6b90d5226444c689390e5e04940358543130e0444467870f0eba07641a280f108022984000873f095e1c8c3b2879f05ca00ec1308a5512e617ac084865915d6074c07c855b03ca07c409f814707c6052c06b40799312263449c86950e5e26341a285f90e1e261c56a818f032201e40d941c3849e1d7a06bc44701ad03c64c880f11312152c46789b309ca173c4c64111931e093c55940f18222261c07885e9068a2dec4c886b90d522b544c6818f032224e403c86950e5e1c3c0d9c98f10c6233c172873f095e0bec3b441119322151c31c89b281e326443da80f10c721162078c6b90bda264449586a90d661aec4c3882f01e20444417870f16f61ed4495821f082e1d0c34a872f00da12bc19581ff0ecd04464c4873f0ff6170c1ec87510ee61dd44e0852681e326445bd89d90d7217b44c787b50d521aec17d886f131201b4530409191ba2c3a036c98d125a173c036864880f30fac126897a80db19ac3114045808a26340c481c3030e061435486b9131e218c3198991125a219c4ec84170f6a0b944c48a6105f6150c55489870a222acc39f8750808b011423f898e808b03c403681eb00d6100435c86a910d626344c385431312263c022806b10d6261c2a18989131e07ec09281eb03a607540ed80f1020a14fc198863310c601e417e8931073d01164c8892d123e118403f8045061a13d42fb867101220f5428a8a3081e301b44ec898d0fa501b635c86a908f20d14435898d130e263c03682ad0a2624bc32c80f901e2218c13e8ba480db01ac23c886b130e150c4c48125131e07ec0f581d303b610041a2845305660444036807f05f901b608281eb08021262035c6b90d5204943a7847900d607ac0c481d310d6076c4c385431312263c157874304c2093c0d98863055601e43ca82fd131e261c2a18989131a24a43ec8b1700da01a217ec98f13120c144f2810d0bed06ce4c6834b06a603c407f845901f22644382892d113606cc32c84af0a9a153c3b342af8e9e11e4035818910d6261c2a18491131109f615785f880df263c12c84f680d7252c3a78479024a263c150806b0e9e263c150894b08f21ae435986bb0aa21ccc037898914c2179c53784dd0d0e15cc2ba851904fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec0fa81831316261c4c686110a26133c12f85eb01060742267c7eb0c660fac46c84ce85cb13a4092898f08f6163424882e5131e11ec2c6849109d21844427857b0c66262a172c98716ea0b941fc82fb0c0225dc3a88633131515ee1a2847b0af60fac4bd898a8af725dc2bd458d824a11ec3a1824f071a261c40684d101ba15f64c3898d0a26171c14d457b901a1d42041c80d09a2020a2bac98f08f6262c08c84fa8adb2634298c513140d133e2988b6a87c3133c1f0862d130d0f8626789150f6e1ed42b685cd131e11ec092834507ce0f84092898f08f607641a58863071a064423b81f5131a2324022898a87c30f8436c85748adb1cfc4ba44cf922a263c51b87b70f6a26cc19f847b0af61d0c26781d909a625d4092825f071a22942b6898a899f1d0c4c78975130e11ec19f825f0bd6133c4c3833f0255133e4c484cf08b225644c544cf930e2034267457b9366182c4c7847b13661edc3da89d905ca0bec4bb84d312ea04941a285e507c215d60f98a04889316ac224456d8bd61b3c5918660899f261c4c686d50a2623a426786588ac732dc65f89f6897b35fc41f884512be12f2250c20b148903b6076837e88df26444678848889f1b7c4c741fd83fa113c23784a08abf1944343455d932235fc6c38233100a1554449848e8a9b153439f86bb1699156e56b849c86cf1a7433a8db085630d9c158454f901e15122a6c0451315106e4c48049083512ce4c5840d020a12cc0fb80491399152e49c8af08a930a8414444978c5e1b0424b45478c5e1b9c43d44ed82ea262a16cc8f905b1050e3e584ed028514ae4c4807500be26d2220c4c3068a1102259c98b009210342594525854e2a82290c7af0e2114762e7899088ef11ec0e943b18c960ec2011c24f08ee0f8200bc2310e42005a00fc11d0046007c00d8401171d14564d58a8f065114464268b828a1f262418680be8a1b07cc20088ba87831b6c194415f939a057a13fc47f12b508d655a87d483ff1d044c484e913221c3c0ec81250a2e09fc3b481ff046a07d40e9855d131a18dc35286eb145a14441e040fb9316046407d44ed95c2261a142c04b050a13b21fec98907560eb424e830d018627d451243f787ee0ff44ce44dd81f6262a26bc9dd07450a7e4c78255053d0a9e561899083ab20cc41b89e7198500460088b13076604e459881d484530ca415382288977118c3d94011802204644c540118022263221dc525103a164a008c43b13ae118c57f801103c61b1c2d9898a8023262c21d898f0e7e2d242318aff07662c54008818f03220cec3fe854505f6144c0d4892f0d320ad2235c6c70a2624e42e9443b82722cc40ea40a18142030a21ac46b08de26721a6c68d0c5612ea008c43b069a10c40ea85eb16620ecc2318b1515fe2bf431b86e70312263436384dd0022135c44e8865086a2d7221dc4310875135e26b898c89bb26344aa44d78bc223dc4474435931a1b1c3738b030a2623dc393434d869a010c4c5434d91c60d34218843b03aa2cc41d98b1508c62bf421a845115de2e740de898b0ab225f406384c580ea031225dcb0b072d10d621d85250dce07cc0d181bd02be041c262434d869a262c21881d5166210d2259c98b020a27f221ac3b31626118c57e86b70e862bfc199898f061a2644387843485ff294c3c884d505fd0d362f5834c887730541568464886b26344c8843b0c6e219421a850d0d1e233c2af83d4886b26344c8843b086a263c432879f05f6233c49c827e81d7263c43182e281a3034407582c289632e8459b44ab931e26b417b82e48783137c1ea41d5931a2f543cc818903a9059e5cf83c102cd07e623781f8894b11fc20b449b85f22db2056c989061a2a12029c0ad13e6014a058c6cb172a02c2007c40d001d12665fb8c0c810b32dc37e8b4480c3018404282be81cb03945c744978dc61afa23cc5130ad911c64c8892b153911a63238a8088ab0a84152892082d3117c22a891e81f703ec0b6816888cf03e443b44618d8e288a229c98b0092262c080840d02bd111e4c6863d0c4510ae1e68abe863f143c18f43e3809607cc0af437d8bb62d321a9c987101a1be42bd873a805b262c0b888a9005a156219dc60f114d0c8e1f289a307c10c7e2ca87f306f904fe38d8a7f027d08662688a5a842f086410b431383ea1b9c1ae4305865a21c401a818085ff289c3b142f18f0e12c450442db88ba272a120c32d0b62089c4c883a312560ef454e41938482064c3e742b195321da446c8876851311442554283931608b4158427b8d12242434042438c6a1cfc49688ed130e090c407880b10120a24121892d035609ec38784ad0e1e175c42d82ff05b60a0c17885d70a22196a178c32f112223f43224289920a242c178892d0356261c13d870f0bae216c19183050076175c14481d912e62992182c99f1116244a178c03b0bae07644b9865a85070bfc16d8323050610ac3224243925a06ac476827b0e1e175c42d88f316f20d9c16d824305060cbc288864084871c3c49685d710b606ac1218515130e0c1418982f10e56263a189c1d90a410c16496849b0e1e175c42d82db0356090c288832f11220bfc4cf870f125a175c42d82db11fa0cba13dc9471245090e17f87db0cc60c7c17884b2835706ac3da87b70e7e20b20e5c10109c106ae5bd89d90396237413d892d0bae) (q (ReplayFast.packedGroup 6 0x14a43c18483092602944c181d500de32ac327883b0dfa35fc3d7803308a20ccc2d880291b760f84697898f1a0a32dc65f8b33137234444218845014e2dc44c380e302ea2bfc5c2863b17d626345ea814e83cf0c5c4c8415b8ae619fa037c4c900de26320a7caf30bdd039e6dd8b8513b60f7c231813917ca2f841c3873f087220a42288d951a5e263c59784f5092213f465b830b19e22c4c17b82f919461bf418b88d3106226446bf88390a460ccc2d880290a6a038c294878309061b746618cd9136234444218845109602946558cbf166633e442b8d0d149a28bc6d08db3100a15542478803100203a46c385331a46346414083a705a102965c28bd51199020e0a584e080df11444c78309045e0ae4040834b045e263c1848451053e13dc4e7825b13222a7c1998a6d12d900ce0128907122a1edc01989b3131a183c1be84c311c6176c2a6898f0dce262c4aa806f130e18ec26682fc806726343db80250f6a132404187b7122a241c01287b50a9a1324019898f0c76262a041c955130d00f608384be80671b9c15985e70abe29ba012c025131e11ec27b8033131a0094041898b023200f4483891513b2238c39a825d11c6263c23d84fb09ea1a0c0524033982a0f845c289db07be10e44c7847b1316079c09c8be5105200cc65189c5131a00940418dbb023200f44838d2f0f5e341451b8d9509f613dc27e873f17d60aac65b8bd505f6119437e8b8917322cc46558839167229dc36e89670cca193c67d8a21137220ec68685331a2234a44218a4d0cae1abc0538da10b9e0c5c1ec88550ff20974315842301cd00ce4c68025131600f41f08915146e2764019898f08f6262c01289d9131a046401e8907122a238c27d84f709ea179c34180a48067263c23d8ab3130e04644cd84f509fa0c0c18582f504ea144c08c834b08f609540f1877f0c3e064421e8883006617540a7815b070222a40a383b507ea0e4a12acae90cb2264407c83f112620dda0e4c1e304f900964c683e1170a276c1ef898f08f6262c0f3813917ca2f545c484391052305459c84930e86020c6dd8119007a0d2c48a8d2f0f5e341451b84fb17d60aac232898303aa07242e7829917322cc40c88433087a272453b89ad196e32b42b1896719461bf432789b91442209438788cf071620ec688853303e6238c42d884310ae36541d78a4d0a4625bc1d086570d5e21442f58da1004a1fe407381d905ca0d720e4c3e1170a276c1ef898f08f6262c0f3813917ca2f545c484391052305459c8493023213ec1558465130607545ef8beb17e6020c6dd803d0696241c48a8d2f0f5e341451b89911afe0c4c4c8898b0e86020c01e83e1122a1ebc4ec82570b9222ec0f983330e8622f446c8991131e11ec08c899b04aa1b945ba825104960c0c18589870bd6144c3bf81cd0392167c0ed891114be24c43c68269159909564c7847b023213ec0f38c1513362e144ed83df02722f945ea8b89087220a459c8493055611944c181d5194632ac327883b1afe26443a18dbb131e11ec6978d05169a2cc40148a7708a22834332883d1372211468880a712ce0c2412d8255121a0c5447a896b055e0e9c08587e086270a640c889c9135a32dc65186fd198632ac34f8b99166232fc41d8a771666259c4dc8a211a2214cc42188571b0e211452680a7145e2a546d188550aba039c1898ad7116628344f442e5829622a2073c72917aa05d460a898715fa167428983c501ce1c9458942998d9a2df40e44083931604644c7847b120e245451b80830e86098412f8259049e0e3454485eb130e07340e4880d131a07d40f18513111e171c27884af1572135444f8a3305321e12041c98b007a24544c682e5131e11ec041897a85cb2a341f3851c814b1cfc3fb87a30f9a0bf2041c47b131a04945cd8339087a261c4c8877f15d100f6172857513660cfc4c7847b07c2241c48a87af146e1edc3da89d908a2176c4c58119010602944c7847b0f5e27643da8a37122a241c1f089b30aea0b943db85db13162e6460a8431170a079c3d981750afe2b1c2328beb13b60f7c5f28bf7064a120c4c184391052124c0ea808309222c4c2748d2f06f627643d787b5146e245448383e1136615d417287b70bb6262c4c7847b01060464228833f15660ee419983f1043626342f582af0a26167c22284f510261dfc181830b0cb213c452f803d13f50ee64c7847b13b21ebc3da8a37122a241c1f089b30aea0b943db85db1316020c5598991114e233c32a437b994620342688cab01ba193c41d898d14ee144c1dc831307f2171c30940a5930e1b345ba81d9143e1304171835d11ca0c4c1fc843d131a08b4185888f0af6029422881e1051603841f4849b0f5202ba052c96f11c622cc246408381060464228833f131e11ec3668b7503b2287c1ae88e5062610f4217898d045a02940f8888f06f615ec0f0828b075a24c418189dc8107263c08c89870c22263428980830b190ee64c3859d15fa36ec5f58c151a0a328c40684d10cca037452d89b91afe3444421898d17aa15f442287290a26282c242829b0772029a2c6c987131a144c23d81c9096e06440c785c7135a203426880dd053515ee4c885df0e1e233c18b84af04021d921bdc96f06f614fe4718824899f040429f42e58aea26cc4838915146e1edc3da89d9131e0b941a28125067e) (ReplayFast.packedGroup 6 0x6f636e81d4837311f45f141b588fa2f920ccc47d087106361ef8be282fb0f7c5f2417987be10e20bbc4950f7d058624a8be082b7118c3dd414f88c6206a0a4c3b30f750506321821e82730464182406d823a01b2096c7b50c61004e32980128247048c28a4117833e129a086c31b03f9039e0c8847681a310440fc409181222642059c117099d02962b38988812707cc14240698f6e0ec200fc01f131501860cb8746807b20bc5cc847d01262bfc2318835007a02cc5cc847d01262bfc2318835007a018405280d10c7a26144c7874305ee01a2068c0a511ae18242c186c50c7a024c57f8b991316262458984e30072076408c82b314c226140cc874d110200cc587406180c2124c3cc848281672cc403084930f32120a055c9b316c102965cc847d01262bfc231883517ca00f460a840516722f545c440938c6a024c05580a501a2263c4c5809305ee02ac0ec8119014a02cc4c885a9147903464aa898881670c5c3a1806881572e6423e809308622f9401e80b30126262c08f80a501561834307898f03b207b44e940b380a2124c15584828157024c5cc847d086200f458983b3166201842498799090502965cc847d08622f9401e8c15080a2ce45ea8b888127024c36a86190a61024e39f809281470c34055409391ae22f2037cb39080901a64c784fd061a0bac4ec8b60806300c40968251150d019e1d9881a80c32f945f0838680bb0414527405197d61ca424c403d88722f94414403387e20522012c989162a24041e1401182fa05dc0bc8b3c8013262c0048989002200f401284c3006628dc234403d8f5e00244c480250022130c019811d131e0c344ec8343094a2794295825f04c2263459f86cf0bd60e740ed89b306962c04518810d00d100ce5b98959031e1ff2008c02507c22e144ed83df0872002458a83b302722f9441487af131e262418689151a5e341451b89d91b7600444c58a3708d21ed43db80330e7e2d2a019c7b50f6e132431388cf0079004660a805d006611ec1a18beb196e0734248879f19462fdc219843d085e0044156874305f61bf44e28325195626342418839197e1b744c58b311666193c1ae85b3023214ac53b89b91076261c0f189671a2209f428985e11086215c346862b140e2ae43a88a4d07b203e446c8a670cae35fc1bf8379172e29e40688b90807b26441998009004a1ebc4c78989061a276433981f300520144116803d0a560902028c991066600a44c4830d1506090408c8162807b26241868163007e045c08d8b5e8067263c23d8b76804b00244c481ef131500261f08915131e28dc3db87b513b2009401984c9001226cc53085db04e200f40fa847b0d7e06f40df898b00a207bc0df81bd08a2263c220833b130e24f403088d907ce0f3c1fc84fd05f607fa030c03b03c601840a5814080a3189c34c81f3067623640f189870076189443b81410296014421684e1119e0da44c840518a920e2a01ec98f08f6002401287b50f6e2984264898b007a10f4028403d9316046400489b3067e00943da87b704e22984264803307c2241c48a87af13b200f40284061868a078c4c7803b05e618944e181410716028c1b481e108860fdc270405182320acc0f181d2807b114443e81b5031217ac352898d12de08b44478955130e00ec04987a70ad2264450b8470801300241998991004a1ed43db84c9068a233c3134009804a1ed43db84c9122a002446c8627151a0f9c1248991148e2632004c98b131e02cc1868b1306160c0c18e80a500c20d2c01287b50f6e1324019845107c2241c48a8a3713b21cfc00487b50f6e009405280610992245437380e680131b9c15981190012078c037840112f6008c12f826110c60abc2f581d303ca014422184450fc2263452f803d11f501464c8838b0bbe233c07c82490372050c02886f7130e05b4033824080df0f841d98139170a276c1ef8be517d62fdc19280250f6a1edc26480610dfa1cfc21c882902ea27643d78907006601bc65b834b08a234bc6828dbb0c4e22ac339831711a607cc4c88d7f17322cc42d8802914f626345ea824d0906255424b87291306124c4c38aff0be20754661856901c6336415485ef107632b441e8cbf108a2ccc4dc8d11014e12ac4b340e783d61afc08c81e30312074a059c0a500c200943da87b7099200cc1f08907122a263c51b89d90dca02cc4bd80e7031a07ac15981e314b9039e4c7834b10c60acc0f1879f05f62634373873f08a2223c4aa8751130e2e1c07040b38e7e27643d787b50f6e0f84012803300c20d2c26484510ce60c5c0f9899100520acc0f1898d12aa261c2b482a900b62a0c02f80b3045a2d02070c2a90ad1029623d898e80c3018423d898e80c300943da87b709921cfc4c5804503ce27643d78d0507c2009401987b50f6e13242a1898715fe24544c58b9908c62cc40ba8907008a189c39f869903e6239c47080e7142211444c7833303c201bc0308543130e28444c78ca30d862784372831d061623bc07084e102b60bc2030c0a50666262c01484510b62263c0f0830d10de2dbc0fe849d0aee19fc27083a90936297c0ef81e9041e05840308a24814b2c4c18b83e1170a276c1ef80250a862bfc231813917ca27643d787b50f6e00cc5988be1070e10e4414845113160ccc2d889870e7e241c5cc80450d3207cc01480e302ea))) (q (ReplayFast.packedGroup 6 0x5e0e081a3002e24b455e848109d224b431e870f0f6a1edc4d984c90b9e291c08388cf08de1fec42d83310239070600b8abd0f6a1edc26480da8347263c00b8989157a27643da87b7099221bc30a82fb07b21dd43fd418b994629a435a81e682870dec299411d875e068a00bc11d1392005a08ec017031204744718143002e0b3c4c34143919e1cfc38781430382280c2a3818b113107064c4870f0e7e233c471854f0a2e0704102418b90f2062a102c5f50409068e0f984e0823b005c0d18207041e1c3c49c873f119e13a42288987087a002412180db0a3e076428687fb023a0edc3bc8775163e09042b083d90eca00842e782a7101e00ec5468052842300ec4f9420f931e0a8400b8865130d081e4c781a3130e26242a282fb05ee0f643ba87fa8347084400b811f0e7e233c49c86e708a2139c3068207131e18dc025800904f6147c48185610992068c1188713024a23fc48b832f020e083a13dc0091282147c3bc8560842318241038987131e26242a282fb05ee1cfc52d83d90ea61d5c102420f8d1e2d3a105c3751479057e0f5815f1175005e00b898e8407081c10186be828708441bf40b181620cb200bc9870e7e005c1508451119e240c004828906d60ccc08483a30462083c5b1862706660a84144845107620dd41b88633023a008c03682430b42050a00bc70f125a233c153838b00121cfc13d870f08e218f4228892d0786217c46782a70bbe002439f8903068a008c16c854f13121b9c28f84e909ce158419582310e26005c1cc891304160cba13dc317118a081c3bc89bd0ac21bbc28f89890a9e2b62107c50b0a3e1cc20a1c8710285082e083851904f5008e08e8022840b14e43b08421040a107a09fc9910c5e263c09f86c705420a2449d851300121afc103880d04160ad20afc04b03e6057a061c98903de030a051c0a313110836106817f13a506b60d6820e85e32b4c355427782760bc2043c989061a021a11fcba10531021e4c481f7010d02ee3ba877d017507b63948996827f1ab401640db8e7e0c5a067c277044903363ba877d047d02ee666838c81431f0428d408b995607b2016c02d131e02840458abd125a247c49686c70a261ed43db84c90cd214bc33185db08fe144445e408b814211ec4c7402d8dce1ac44c780a1005a1cfc23f8b4c805b263c4c4830d132207d4025892f005a081c306811f1366156440883d70b6202ec438402d932216a428983d50d8e263c4c4830d014207d402580c3082a1acc0db8475038a11b4016855902e605bc43882270116033c06d813f08960f342d8408b8096030c28989890d8e128c576809d019a112c1e483cd01150f5637186e907c2235c26c86f9101a0f5202ec45d00b90fd6084874e87c3263c4c8821b009607d44c4830d0f5a0fc436d88730b5222842ac86e1082a21c21e8c105081a057a1c6ccb716890c9e1c6851a814302843a780a10213002457d40a18dce0f4405089390a261b1c1e18327101a04241ec43d18142233c4c4873f131e1b6c0fa804b1206057c08082a31631028602581f5131e26443598989061a1eb440680a107c20ccc22883b11312030c20a80d910e20fa41e8855887c31be449786e303ea262418687ad0186033c2de839d0fa6247c4e984170a020d2c30688cb10c6189a1e8c96f10e502864c7898903ea012c39d80a107a221bc15287d2817701d405d43d5925e0f0c49f855683db06fc0f643d1931202842a2438d97aa2c72155c30d131d08364718a3e84170834105838c847f333465b87dc803b11441a783a28037263449c83d5047e0aac32d4019806a0f444c58035003a006c00c849f10ee047408f88d90c4d0f464c888cf131605c443b814707a2047c31343cd879a236431343df91b2132a134c2690e9d0f0e2f6800912450bf60ea82fc8773341468643b587ce2b5a1d9c15909c10ec619985b08743183445e439380a22f5c5c4438d8d8e11e21b1c47b06090c8e2d8832c832f1b243608526824b1ccc22882a1024a1cf41a284c3131616c4191893b085e065c4c689870e0622bc11887130b5e18d41c68633023a01b45928362871b263446b829d095a0cbc48985d10cbe078c362866086471ccc4c584c30a9206441a28451098622bc1188a2b0202218c319419f93120c3446a419b90c618ca0cbc1970336067c49d85650d4504961278345098604941914381931a18f42b6437f84161d920e3c1f50dce071a0fdc98d0d0a07ea1bec80d15b1008e1f5802286f7341451041e584720ddc0f241ed959207b41bbc9e7197d0d364c68513125e135426882b48677134435143258f6e1422088c259080e1d7a064c9890192044218dc9af050d0c4e15082a5108e24bc4c6415b82b6269c5cc84ba860b07bc0e342fd99e236542c2421d8b6a08720afc15f13150bc6178898c84db03e4136887685e31ca454b42e58bb21f42168c3f10fdd0ab6113839a8557078c233429f93122c4c2ce87b8853305d459b428582ea2c72140c1f700fe0312134c92b0012284a12ec8710592096e43882c50596297a12ac4bb16390936024841884930c344c741498292269c5cc8ad2843f13b459041ff8e1e24e41fd85f880df05e40be882900a201ba058c0b1131907f6347834c83f3019c1e141ed99b626c20f3ccdb1371079666d883a83ab33644dc41d3930607520dfc9831989) (q (ReplayFast.packedGroup 6 0x1bf408c81d913220a2c6dd8d0507d202e40ac81c10c4e379c423871915ba15a446c89d9044e33c406a86a1159202dc16280ef059612f42ac838902de2aea09fc7b70a3d015e4c381d902320bdc01c89f300ad04c64c381d9131e24bc003863d08aa2a040aa863d125e2a044c381d9131e001c17b80390e1227cc4b98131027e233c313415581b62504467860d0c1e02ac4d989d30a3e2d8c26482310ede0a5c1ec803b101e153c52a87a712e604fa052c5a3014904fe4c7845503b2046449786e70c1a183c35d86a71366174c39f851f09921c0438385a3025216442c5887101020c7406a40338072076408c8033147a0d842b44129958a2d6a05cc98f061a24bc31e860d0c1e26cc28f88110fa60f5c26482a112fa045c1e182310fd202e405b8558804b046401240b193120c34572892f0c7a0f5c40881550b6200fc058402590da261c4c4898f027e26440f783fd0a4635fc1868ae5196e1ca45f58aff029e05e44158025162a0a640be80510252328c41886fd107224046dd8b8502c22fcc4cb8aa7047234bc0ac8de705fa2ccc65f8cab0a362f540bb415983b20c341508451066611ec4be896f06422cfa09fc9871312263c49781290e7e18f422a8b4301b6250446788b91502183430788e713a626cc09f8989061a2b9439f8811076225f40148b8f02ca067c0018035007e03245b28107010207d43c98204827f266411e847b0a8904a64c48987131e00c409f81c5025224da09fc989131e261c1868ae50262015c436408f995a32fc4fb40579322261c01882f70c7a04840ec803907e224bc151821b11521cdc582808f00ae05cc2258abb15a904c64c3830d0c7a1bcc49684551502046404780e3023f1f4c5c186e481c7076408c80311182092c36740b182b200a4196408f8db602c411383ab16562b3a025c1d9007200ca016c6fd14d500ae49785131366147c3514007811e001c07186c70c7a00b42a1898f140204c430682030096144c4d9815f00561b1c31e85430a2624bc3a186f9101a128c2cc859b078622ac280402b85ce13c425484db0ae200ac21384c90fa600042f5827b027d038e31e8007005a023c36384e7131e28043068203125e144c4d981a3000e023c0ec8743023e1d0c4c7824b04a2038a0d1c15f05ce0ad20afc92f08f6211a08fc007101a1b1c31e802d0406023c500860d136604c428f84c916c61c0c3b885a90f49038e363863d005a080c500860d136624bc2a1898f0a3e211c26480ab15de17ac372813f08d61c042f140d1810208a2066c16f02e60c2415081e10199001e00383f4819b034411182c704b5001e003860911ae1cfc45e409d936613aa003c007132202744678626813b183c3068007132218f400b80ab131d001e003809d020a1cfc0af40bb844e0eac1cd409d823202740048de7000e18f44c789870e522bfc0a78b8502b605f40288beb011e0764697892f0a4605e441481751b76341414580bb19461cfc18b8831038235fc56e80cd0ade15e45948b1302c22fcc5cc81ed0f8206f428d8cab037e079441e88450f6228bc5268d271a22062c5ea85ee819b001c04785b9131e18f4497898703b2027405d873f062e35fc0e08aff029e05e45c2815b02fa20a40288ca310620a2c0048de717d634bc0ba8789173212ec5908bf303da06f43be8add0a4636ec6828cb70dfa2a9c11c883d108a1ec45178a4d1a4e344467880cc8177261c17b803900a628f44b9800501f2139c555409d8232263c408863d125e0f5c04e85b1000e261c3948aff029e2e140ad817d00a22fac0ec8d2f02f220a40ba8dbb1a0a068c145805301c6127c56e8ca30e7e0c5c4188d7f16fe32dc37e8b99107212ec3138735164223645f981ed154e08e441e8845170a056c0ba84bb16422fcc65b8ca3009634145ea8b1d0a3632ac65f80bb03ce344405389670bde2c4c0f782490ab6131204ec2a10fa5001e31e892f0c1e18344d983d71022047c4c78987011e147c0ec84c90fa60a2c50a82a103c224fc4a3873f115e1c0c11885af075a0ea41d389dd06160c0c52f899d11561dc445480070c8a2a62029c98705ee00e41f88052811f0fd4047860911ae189a047c20705b2023c51b82071312263c186804b0c7a083c36381ef0a2616a408c80c3082a189c46c809d101a1cd425081f301ca0014519420f841e081c4678626841f35fc291808f0012379c51b8cf1040e34bc58a806702f22e140a4817d105205d44c4898f061a3654025863d1b76261c57f82791202028c5908beb00a203043948bf3132e124c10781ef1311083e3d6820f19461cfc0de8535117605d458a8b990f821df437e80cd0a3632dc16742d99322233c313421b84360f02167c78f0b09083e10d86db07e221cc19488a1016203cc37042078c1e023c30689b282af2f542f7408f82ae0424047415782ae263c23d87d2840b187434441c195ae2364215840f0051055e0ab81c10bf226420e0c63d023224bc40883d70b6226244c7830d009625940f7807510e215620abc3f50096261c4c78017132205544c3898f1312012c18680c1002e264431e892f07ae20442d8887103de15620aac63d125e20441eb85b1038221cc4b783fd02ae055421241c193120c3403d87ad033e055c01441a395ae00a40f983de816321c44c382f700720fc44fd8ad70ab602c208ec6fd1591) (ReplayFast.packedGroup 6 0x642a1801d0c7a24bc1e1873f11560d4a00ec0030002005400c81eb131e007408c84dd004a2c2400a402593222a542d487cb0e7e05c4066820c8033000c00080150836263c4c387e7061218f4497816911c6006458480148033264439f87350e6628fc0bf820d0032132200ec8e30e7e286200cc0ff0682034404e40158002000c02e80150002000c02e8991020a103422e822f07361d2c31e898f06121f9c010838500fa0d3c00c4015930e00544c7801d12aa2622010c2a1054a219a00ec45d045e0c4c4f7400187ea0002003cb57131d000643680011322001c00a80da800f00044c880070f6a1edc26480da802b2644306860f136617e2003c98f130e00044c880030c762af2000c0150002001c009c6c7025a18f42a186c704fa0e044068012800f005400086c7025a000c4c7863b0fa5000600e8987002a24bc001863d027e00840ec8007004e01f40d380b30f6a13241e186270cf623640128000804f00844ec800308ba035415c87ab045a1cfc31e8015130e04fc01087b509920764497800308ba04141e186270cf6236401281eb023226ac0e08063093d000645080010651001e01087b50006001c18e86e70dea18f409f84c9125e117408283c30c4e24fc33e867b0b0e162453085c50b921cfc455873511a607cc2b584af034a1e1c4f68ba2804b0cfc08d802f152226ca010c0030fa6263c31d898680031cfc000828312f1007600a898f061a000c03f81f7130e1174082813f004227643da8b3b0f56035426481d902320a2c39f81c1093a0cb4140801d00c500864c78987000618ec3e9401d808626aa00ac003002a1b1c497863d078619c413e40159312263c186800300fe07dc22e8105130e028c05f83fd008600544ec87b50f6e2cec4fc84c902da03dc00e89ab061a01fc059806505b5007604c809710ee051c1e683b2802b26240fb83fd00fe0c3405f845d020a2044058810311f613842ad819f08160fbc08a81af0195003e19b81ca8007000c30488d70c4d000e1fa892f0042000c4c78309045e103431e80b707862a0445a8a830232003c31e86e714021834307802a801f262402481ef001e08bc20680fd02020c244c480bd00922cac02a831a801f05ac1cd80f510e1000e1fa8987131e003c4c481311322000c39f8989027e24bc01083090dce076411780070c7a02dc54088ab0fa6293c15c8b7f0f6a041c07e808109921a2438c862711761a2c00288d30ef60c4448985a70b11003e00789870042263c09889910029003e4c38021131e24bc18987e703de0c64024863d01821eb400e899100322a04007401d8fce076420683fd1142138401481010e3226bc10b832880331f4c3da87b70992036a007c22f16560124184840d001e04341a7801d135e29d408989dd050e0324148829303d210d4177401586261f9c497822f081a18f45408a4f16562dfc07e8101135e2b3c450822514360db40ec8018800700844c78309125e08bc206800f054200241998451011a0c545bf88f5057225f44ee845b0082020400181070e7e009c01a845103c20a843f3822f081a2cac0868b65135e0a4400a893106ca0db4012402793121b9c4b688b1127e251c34589131156191429b402583be04f2010c3f510da008431e80250dce2804306860f0055009631e892f0786251c010898f016e2a0428986c713120c3401280270df21cfc40688ab023214ac581827d0bc2258c55c85b711b228cc00280dd10e2136c1724027931e2624186863d125e02dc540852b0062046436d863d125e2a042d483f1006e009c0db8b1880630c3449780b70686047a013c30d10fe0514196897d044e2cac45040258042263c49780b70c7a2a042898007004e18f43638989061a144c497803101c6009408f40278e7e20340308027131207bc0ec8119061a2b9431e892f150216a41fe815913a618341d081c111b215a44fc893300f62282013c99107161c3c52d85cf064a0cea012c03915ca26242d483f110ee027c4da811900f61f44450897c804321b4012898f0e522fac57f814f02f220ac4c38cb71b7634145c2817502b605f4028811903b204c44c88d7f0dfa34bc02b8b130142008427c8a4100a605846518bf31062009c4cb8aa7047220f44228b99014d02864c3811903b20094098899105160fa402b8b13131e34bc37e873f0a4635fc57f814f170a056c0be805102ea04fc497872917d605e44158cb70c7a36ec54083c3173212ec5908bf3132e124c41c80a1130e076408c86e70c7a0bdc01c870900a628f44b9800501f2281c2ff86a90d1a19bc05240a199462a9c11c80c5007602e439a81c103e61c642b480bb076220440838de70f6a0bf41388b330b8a32fc2e48cab11020282062c52303b204640ba8cb70e522fac6dd88a910e20ec46f382fd166632fc1938caa814f056c0b08bf3194632dc68287c10a3632ac65f8b3303ce3444053815712cd02e6306860f0992274c4d981170666282205bc2a1054a211a02bc025131e04c402b8ca303de0c3469786fd130e04640ec89910a4635fc57f814f170a056c0be805102ea24bc3948beb02f220ac65b863d1b7634145408b9909762c845f98997092620e45538239016e13e403a80c7107a0314678884500862b246888d27149a28bc3d88de701ce1bb40c789ca816f1cfc497863d150207bc4c7830d1a5e)))) (q (q (ReplayFast.packedGroup 6 0x6c41b4808281bb2abc6d98805107e27444228d87016636741ca40879b0e0d9c04340958822025206dccf90fbd02560f8809481b3346c2dd87c30d2d035e23d86cc81ab1cfc13240d3808a24944c440d18dfa0752067c6fd047103364c883f10439031e24580c6818b024c06240bf82ea12c2015c175005502f642980be814f361c05980a70466024c05e40cb811a121c2aa80ad0a45032665b86fd107102860518d0d108a0284063c84b149a024c55780c5891e36cc05c40c3908a2934060c84b155e02fe0498db3017b121c05cc805011902ce357885081631abc6d140ad945e2142053ca2f1b4502966898d288147344442040a19a2234a204fc1791055026e0cc882a813305e441440939bce201a048cde7102d02366f38814810f11340dc89db174212ec4d38bdf070e2ce45538ac91a22349c5268a2f1b422fcc54b8cab197e2ccc67c8d0d1a4614cc6c38d9d1b6a1af44018199105220c40de8535107a2114429855508260e44708402590f60092042c9ff0699001e003898e80970464025408187a2262a038c8d10485019604984e080c30cc420080a280af037c0d640458002292a002c6e70a860012021c40d019d00ae0fc8b36803f2e141c7401d91f21c2a00bcca300c1004e4d48950801f173c32d400589ce165c21d4001800a00041988991131e11fc00e8017068a003c09f86e700260d24046882f03b2011431e892d025e221c48f80b70f6a007c000800506622644496898f016e11fc18e83db05c5007e00f86a7032e00ac4c7830d013203ac3a188ad00c900ae2c380810cde19e4324897708121e1c3f4802b00760f2c16a862512e617fa015c4fd101e0f6200fc001000a18f444387b5001e04fc02284c9056500760008005001e04fc009833113221c3c41781d9008a24b436385f90a2620342358aa5056606a400e80f90b9e0824158833b0f162b4200ec7a105da207a009c001000a0cc40098990801f000400283311322003c3878090801f263c0008005069226240f78401061a00ac00780d715ca2964151807b0f56143c186847f025e0b8c00e83cb05f2026c12d8180801f0004002833100ad0016002801f11ba175c00784e4803f0004200801f07d6070c4c7401f800a263c22a809f000a0004007804300e224b431e8085010e005c00f86e70e1e100439f81d9025e233c4c78045133211bc58f8a8101f2028401d8b2d120a0ba445f40a18252270c0b683cf048213f41a882fb0ea1027e00080050086003c31e80850e1e1cfc467898f061a007417182fb165a1da410a862b079e2664378801a803f263c200898903de0c340648ae508aa2a0400f807c810f001446785f90e1e18e42834085801e015a038c005125a04242404043800211fc4c7400f801e01c400288dd0002010c49e8242801f000403880050e1e18bc0428401005224e402180450c661cfc4c788cf07862a041278947127e15a4007825f04c217ac154806c801f2af400787b50f6e13242dc8497118e065c4708aa2810b09a4002407196f60002021c0050027261c2fc839d0c7226ca002c001131e264400283f5068e004c23f863304c22b2a009c3f5130e00044c88005131e004c22e8103068e262409980ad010e01fc3de804300e226ac5c6402b88ae11ca00cc07b0499001631e8001125e263c00c800500560fd404286070d8a18f43e989b3028217b2042c991131207bc1868ae50366117c1e1402b800201144754005931e00044c883e7022211fc002893d0dfa32dc5f58729170a276c0bc882b19460fd45ea818d00a220c441c863d125e0064097800f0a4636541da81d905162b740ba8de71a5e35fc6828cf10a6a20f4422802b15fe056c5ef8bf3132e025c6888d27149a250c2998d231a1a33e40428cab0a362c745cc84ba805724bc31e86c70a262034581827d025a06a411d400f88fe18cc20083e7025e26240f7830d07fa003c1cf891910c61bec2968b01029a026c0c04005800201144c883e7003204bc4c386c70a26203438d84a304260014015812d0fa50066000898f08fe24bc31e8991025e0a8409280a10d8a029449e82f30776114439f88d700320a743e484af05f6153c1748809120a13f43cf898909a6097c130830b027e1b9c2f582af0656167c22285cb013e111c1c186f512c502964c3862d08b223aa050c98f054200044c8847f025e0f9c050825f04c217ac2cf80a505e60ed40f08ae7122205cc3e5810901e6218c22880e0814b0004050826104be17ac0228991001211fc31e89870d8e144c406821309462adc2a440a387ca070a050c00109862644319409f9222075a015c989005607bc5ce809f11460cb2002c5130d8e18bc0028a931466244c07c893b01da13ca04fc98900ea034c05f409d82de077c5ad4099931e0c3406b876c812f328c65b86fd0fb902364c787e70546154203ec32d044e135a032c7e90f0d0186655808480af261c4c885f9073a18e44d940559a0a215c01f8d1080a734144208d1119e2022a01fc1d506ee079a01bca1d15ad00d64c4807f061a1ce2018c96717320bc2015c989007e0364061400785ee001a013c28b09f22b6c56e822110e22b5c3c888a911b21d12012cdab0d3614ec3c889a90f0a206442e886114510076186879e80331b140d081bb124d005601f8558800732dc588811c8003000c00080150836) (q (ReplayFast.packedGroup 6 0x29344b080030f3a10c45ef4007801623c4497872917d600ec5c289db013e36540068cb70c6a01140ec811902ea3054490813713b21edc4c78d2f000e328c37e873f0e1e233c4e28839163e2e64218817d00a22ce45538011001623c46828cf10e522fac01d8b8513b6027c0228c15000e328c4e28cb70dfa20e429a873f086205f40288b39012e028c697898f1b2a00340ec81190a4600c40138dbb12c2293432b884b0126123c04688051b662d444e88d0d19f2005c3ce8bd517bd00466be82a706562dac57f84bb16421e74008847f04fe060c17184fd131207d418e82fb09d2064c3a840119b760c5c06382010fc9001e5cc8cf1001600f40228c1500762e144ed800d11e224844ec8007162605240be80511672032429a898f05ee0bac1818ab308ea11b4682817515a62c843ce80030146002c478882f1b7607644c782f7007225cc697892f0c6a2a046828d9502321c3c4678129013a05cc0088a5f0bf6258452686571096024c247808d100a36cc5578d7d12620fc4105803300360b1c03c401582e2005202dc9db17aa063201dc98f001a002c0818991006224bc31a89190f6e1ed436c88d70c4d00560f78014806311fc319400d81ea1d0c65b800b0c6a01140ec811902ea30546ca800d07ba36ec49788f1006226446be892103562e144c78d2f13b62e6421881b500de014459c80c90076002c0188991124206ac49781d90072034a01dcca315f21c3c18b88cf154e095c58f80ab16d6080457f890509761e445908b070f3a031a018c98f00621bf46518523001623c4497800d07ba36ec6ca8743196e18d43948beb008a076408c8c151a5e00ec48c87b70f6a25d45cc8431004e026c0da89c500a220e459c8aa70472016c0228c15036a014459c8b850016148c6ca81d902ea035c4068aff19e212ec5ea808a80b735fc063879d17aa2f7a01dc00b0c6a1d0c00683dd11e200c416e82e105be011408c81d900ce0a2c01d8d7f0dfa32dc6518c150e522fac5c289db013e271441c8d2f0a4636ec6ca843102fa014459c8aa7018e1e745ea8bde807724bc0ec8825119e2a040f9802900fa016c02f80b5015e00ec56f4067801a1d0c31a88d701d500c64c780450096002c01e80390a4623c4682800d07ba36ec6ca8cb70c6a076408c8c1505ba11b423a82e105be25cc6978031001a076416e803912e61d0c31a892f0c5203aa018cb85168e048420189db01f22f544d685ff031a1a3c346805113422ce441c803101be35fc2188bdf0f3a2c44067883d108a212c049848f011a20146d98aaf149a258467880028063076401c8119115205cc1f88b05168e0a2c025800b00ce117c22589df0c9a297c16083e9019a04e412d83730061019e2b482c700e60afa018c295048900364c7804512b62c4c0338cb70016076408c8175182a1b3406a8b85029205f40378051167203244788d05006202a41ed80891a5e2e645698b210f3a2c44067800d008a30544ad8b1300ce03545c2814902fa014459c8cb702ea00c41ed800b17322b4c590879d162201bc06480cf1a5e36ec4788d050e522fac0ec803917aa2c745568cad0ac603dc02a803f149a028c32b80c0801b328c00b8053195601545268657001a0f6c6dd8d950e86148c01380bd19e2036a006c00d06a900c6005892f01aa1d0c31a81d90232020c06880830dfa011460a895b1626019c06a8b85029201bc0be80511672032465b8ca3154e08e4697800b11e234146ca87430e522fac0ec811902ea009c291883d01fe2f543ce8017195601545268657109633c467c8d0d13a22d446d98091091e023435e80e91b121fd401887f081a326442ef8921119e1c3c540847112062c7c15380d1136609045b583510ea212bc40782111209020e497804501aa0d7408c899b0d9a076401c825101a60bdc01c81f103b204641f88121010606c445481dd0546052c3cf888909c10356697800b021201144ad8b1300ce05d460a8cf11b2a01c44c885231afe23c4682872917d6027c65189c5196e1bf441c853517aa06340288b39012e028c422884b01aa24bc31a891917320364258896117be29343ce8aaf002e36cc67c80911a1a03c42474109849e011460a895b1626019c5ea818d00a22ce40058635125e076417b803912e61a5c0818991009628346bf88f11a0a00f40648dbb1a5e33c429a883d108a0304526896100061e745ef8b99047d040e0d5892081ff256c5898b8502922f545ef400d86b20d6c133819d04c600340ca40c19b2a030207bc92f01be034a060c9911afe148c0604013903a004a07ac92f0c6a252c1e140f39622033a061ccb719462a9c00b80c281e3163c04640ef9b0e36cc07480910d7a023424740ed8e7e235c3db89b30db2134c2c08777120903ae23f8b61117a182c30289b2811718d43948beb19462f7c3ce8cab011620fc58e8aad14d233e45288a4d0cae212c049848f011a20146d98aaf16a235fc4e880f10771039e497844f016d038e0f9816681c307bc22940c39956014c02a80c28197361c0588233100a032a068c0fd077e1382063cca31a0a005c65580d103ca015405180c681af233c3878b2d01bd002e022800b0232263c21e80d681bf0d841af887681a709b41c5400b801611ec4c7400b8e7e01140ec811901a6002431a898f054212dc00540838072076408c8b471152) (ReplayFast.packedGroup 6 0x238c214848d0f0a20843908025015a0244243808d0d7a36bc3ff83c5006221a45c2806d04c212e41a0812a81373654291884b005d022e60a8d7f005202545ea8076809f262c4c7898702320c144c4808b1b760964406877f138e144c027408b982a262c08c8305005235fc697809517aa01de57e814f13162e6405f817d00a22ce40ba803916421e746518099138a06f465581bf03ca014c422898916261ca45f5805f155a199402a8a4d0196018e4c3859d0e522fac6518afd0286011c5c28780803f007c0ff8986803f263c045847f005202544c3898b0232007c0f5894100fa07cc4ca845d020a02ec1f1806310e1007e014808b0c9a252c4a3893f131e261c23f880d012a262c0ba8d95005218d44c38119119e1be46dd85231a5e30540388cb70dfa250439f81fd11c216b400f81c9098d018e22e892d00c601dc05b864d16aa1eac33b867d0a09007e6518afd029e262c5cc80bf02fa02644e28051167206f4553823917d62c4c01c801e80e325043bb83d8803f087c3ce8cab00a6328c65f8b3300aa293432b884b0126123c04688051b662d440a18071003e1f5a045c987101a262c4c38635125a233c39f82ff02321dfc34a808b072d015e02b8988812b01e44c34087931e0c2412c84f513b217e2042c99115f2173c4d9406780ce26ca03cc991125a17e4289880d15f21edc2e78aa10676296a014c98f131a00a44c58001149501d64c384a30a8201d2039c1e3009f021427840298052262c23d81eb039900de31a894b0f9a0dba014c98b131a261c039898d149634140278095067201e44c68c1513162bf40a78b99017e11ec4ac8b13130e26242ce8039043e1e7400b86350e522fac37e8cb7194610042a48cf1010624ec5ea8009008e35fc4a28d2f170a36540148175006e28340434097838e21ea04ac98d130e020c4c8408b8efe1782044c991125a1cfc31a880d0ea20f0c1ec85950a3214f44a381fa809f262c4c68987009e1a3431a847b04fa078c33040738d1a18d423d827d03c61982027c98d12a602244c6892f0c6a00244a28333130e203428980790dfa32dc60a8ca315fa053c4c58b99017e05f404c89c51072014459c8aa7047211ec6828cf100e61c445ea80971afe2f7c3ce8cab002e015467c8d0d0116148c6ca8dbb008e34bc0278a4d01ba00a4506408b931204641824089931a261c4c880838a2601ca00ac119002901f639f853e803b264438788cf0a4a20344c889390e1e233c4798af5003901e64c68079149600044c54079931a01e44c3807d1322263c49780091186253431a851313761f8c4c5845108f604641b18a4f1312071c33f407d8c6a1d2203cc009131a24bc4618451130e263c15088f5131e11ec15084510012243408585f913220ccc1448445131608bc08c81cf012a08da03aca7107a61842039c00906f9019e550821880cb261c4c4859d16262bf45ef802b1315011668680a5161a011202fc039050900462918d7f0022264202dc98900ea1c544da40578b2e278a025c45f0bd901165578db31726054200cc98903de0062021c18d013100f601f803b9046028201ccafd053e261a013c0270fe100de6828cf91a1a27445c984f915b61fc40bd802680671cfc3a8402f932235fc29180ee805b02cc0624027996e00b200dc0ad10a616fc6ca4011907e274442280a68017253453e4007800e01144c78a63131e001c00d800b00222644496863511be01dc48f845f008a04645248b6113b211d423681eb03b20744019838b1282173c0f98995015605cc19f82c7057a26aa00dc007008a04644c780111322002c524863516c206ac496891f08be298c0f581d913221cfc4678471104a1c3c54581f314722c7c19683bd020a0ab2008c98f01ea001c02e804503b2001c0f5801b006601dc1a8892f0e7e004422e811903a2061c524847508da298c31a8b6113b21edc3da8975004e228419f802f015622a40b982c706ae0afc118831d05ae1a444b98b27095d00ce0b78056804f117408288fb00ee11d423682c706ae0afc118822d063a0c0c16f812312620194442401b8e7e0044003845d020a01140f581d9023207440c38a4908ea11b4531863516c227643db87b512ea006c450802f115221c412d8227017626fc0a982df12ad006e07180370ad1004600588f0800f03d4003800b0072001c00588f1004e293c080898f0fce0a8c022822f06120ae454182c307fe03f449781d90232211c3db87b50036228402c86cd03a211b40a580330e320b2c16280111221006e005892f108e1ed401388f1000e263c184822f149e04043f382a31506113c1ff80fd020e18d40ec8119008615a425c801a8073264449089d90f6e263c073870f119e0a9c4d98aa100722dec2a84039862e23141008777120900ce46b86d90c4d009e31a892f1501006e076828a80230fb4147400d9b3a123c6da80b8800f03d400588f1000e26440228119007600440ec873f004e1ca45f58b8513b6027c60a8ca3138a32dc37e88390a4635fc6828d95001a263c69780311b7633c429a883d108a212c049848f011a20146d98aaf149a258404b8b3900b60142008c00b007a011460a803b170a276c003899117aa06340288b390192046447881d90516012c56e85231afe34146ca8d2f105e36ec6788535107a21144258093091e02344028db3155e))) (q (q (ReplayFast.packedGroup 6 0x262c2ff856d00d6078c00985b3131100564c3800b0c6e263400780110d1e0c7c4c4827d03c6005200dc011130e07fc4c6401793162e6400d40158b66262a008c98d01ea261c0058637131a003c0088009002a24bc289880d0df225041ec897f11ce0f0c18384b4802b26442918d7f1a5e144c4068dbb1b2a005c1558014802f341400e86fd196e30546518afd029e002c0078bd50086271441c898d031206340288b39154e08e43948beb13ae262403287170f3a2e14655801700a6009401f8845155a212c4b38cfb024e011200ac00f001226344c38513101a002c21e843f086618dc4c5801500e616ca00ac989125e20344c585b3002a016c0f1827d0e5e1a4c019811506450046005800f031e064400887fd13110046005800f031e06444eb898d130e263c044819b1315003e00788f11319003e4c680f5182a002c00f8bd5030e0614008898d0c6e261c0188dbb131e00b4697800f1afe007437e8cb719462bf40a78043138a20e40c6898d13162e6401780bf008e2e245ef8b85167205d425d8aa704ee00ea007c6f9125e144c406882712820f6401c88e709be003a018c01108fe263a00fc98d01ea002c4c6898b15fa053c5cc80bf182a007c6dd89870c6e0074008898f005a34bc6518cb702fa0e4c59c8aa70dfa1ca45f5809f138a20e40188d7f00761e745ea8bde80631cfc4c7880d104e2504467864d03fa0f6401c88e7127e1a142e7841c805b26443878827119e2dac042401f802211fc4c74011802223c44c640119316002c00f8187030a263c017898d003a261c406802d006224bc005801f0c6e144c4ea898b0c3e01f430b8dbb1a5e05d437e8cb7182a328c57e814f173202fc0be8099138a20e45ea8b8916722a9c11c8bdf1a0a011c2788b8509aa12ec2dd82771956005c02a803f002234346788cf88063002c31b898d131e007c0c38185125e218c0188417123100c6005801f030a061c4c78863131600d40058637131a00b44c389890e66203438783d9119e2dac0184035932218ca018c5130c5601a44a785fe805b36544c581750232007437e8cb7182a328c57e814f173202fc0be8099138a20e4005801f17aa2e2459c8aa704722f7c0c3818513aa26344978987101a263c018873f1316041422e82530336264c200804d132200cc54e816d11e60d4444a802c806336ec018873f130e002c31b898d1316007c4ea892f0a26203447983d90f16187c5194031932235fc291802f008e2e1469784bb04ee030a017c989006a0c3403f82da805b0cb4113839a803f007c4c680f4803f262c6ca801d0dfa32dc60a8ca315fa053c5cc80bf02fa02644e2883907262ce45538239131a1ca45f5892f130e144c005863702ea007c4c6800b005a261a00fc9911afe148c5ea8bdf0f3a32ac00b805300aa122c4258d2f149a2abc017814312ce2ab400f8b1d03de12ec30f8b850c2e178446b8b5c805b24bc289880d0c6e1be439f88f307b21e2c3158a330bfe1b4c2e785270072246a008ca4d00222642014c98b02ea2e644c389890b3a2c4c5c28c1515fa2f54224401d803a2634525401d931a0074000898a8043341401e401d931a002c31b8987131600840c4892f005a1ebc48e845f129200a4259840d020a08ac4c4839909de0cd400e402d8042002c4c6898713aa03ec0c2898b0052020422e822f131e01041d2833500f100864c7800b0042243c4eb84f68043263c005898d005a013c478898b02ea18dc0108031130e203403840319afe00c401b4021930e002c4c6898b0232012c478822f061224bc31b886700422a0401c82b9069601644d784f48097017c4c688f1045e262c005863701c20c4c18789af1656012a02fcd7f1a5e00b44c688f1009e30546dd8bd500ed00c6018898c809f261c4c68078807320343db8066805b00e4016898e80730ffc4c7402d931a26444c3847f010d00a64ea86211355009657e898713122c4c2ce8176803f2e6402f898a803705d412a400b8016263400d80011315006e014800b131a18f449788de801b293400f86570a4635f46c380b1005a006c2df80931b2a0032005c00b1319007e526865716a200b2005c01f005218d4005401f982a262c031804f03d6263c012847f1b7600a400f8d7f1a5e025408c81d117aa03d46518cb715fa053c4c58b99017e05f45c48b39154e2f7c0ba8099138a1bf441c873f0076041413b84bb00722e1446b813512060592031c095009e262c02e80f4809f00940148c1519462bf40a7898b173202fc0be8099138a007c6bf809500a218d459c81bd009e00944c5801f1afe02540148175006218d401b898e809f013c3ce8bd517bd013e6518cb7154e263c23f8dbb1a5e2d9c01dcd950a46031a018c031131100de4c5804903de0c4c08c847508da25a422f855916fe0972018cc1519462bf40a7898b173202fc0be8099138a014459c81bd0072087c3ce8cab037e079431a8beb131e11fc6dd8d051a5e3054651804716ce2e146ca89810a4619940c5803a804b00944c581eb03990096697801f009e262c4c78119060a022c6dd8ca3182a2bf40a78b99017e261c4c4859d00722c4c10f879d195605f40288b39196e2a9c00b8055149a35fc37e8099138a06f411c8053108a05d439f80290c6a1ca45f586f91a0a02540e681c717aa018c6c380b10466026c01b894b012e) (ReplayFast.packedGroup 5 0x35fc6828dbb19e234bc0238d950a462bf40a780171626261c4c4859d002605f45cc87b9043e0e1c60a8b390132007400d8a97001e000c05188451096003423d898b196e2e1401481750232023c27d8cf917d6009c022401f931a003404189868037004c5cc87b9043e006c4c5401d8926032200dc175027500664c685130dfe28ca00bc00d0686002a00ac5130a82184427f861f078d00364c688f10019004e015898a801b00344c580011319004617a83f2801b00344c6400f996e03ca006c635130e263c6ca800f196e00346bf89910a46262c00580611b761cfc00b8cf1182a2bf40a78b99017e05f404c8175170a12ec590838716721014064853500320c3400a83f1023224bc28985ed12322a044ec861508da11d400d873f1316002c03088ab061a04644c386f90022004c0f98903021e1d6428189ea802324bc4c38513101a002c55287550eb613c436980110a01006e02d825d04de1fba008c59b0021006660a8afd029e262c5cc80bf02fa05d45c284bb16420e1c59c898713122c4c014859d091234bc5888cad011e008200bc00b131e235c0238989125e03ac30a8918802b261c406800b04ea09ac38889d905d50036007873f196e261c37c8c1515fa053c4c58b99017e05f404c8d051b2a002c49688cf0232247c19e890315022764678880d0a2604dc4c781ab0f6e34bc2a58b85060e05d425d8b21070e2ce420280c90a6a00540308dbb104a22ac47385ad00262624446800d130e144c2f886d300e9003641e800c802b261c40685130a961c3c4c58119119e24b439f82a713322a7419d82ed0ed60a6c257898906a2225c16480e48027262c36d830d03de058c169866704820394450807b0575003660a8afd029e262c5cc80bf02fa2e1425d8b21070e2ce46828b1300521224656808f1622015467c85f30019004640c879a801f18d4007898b001600444c38b7b010d00464c88061131d003e6dd800f0e7e262c0058987125a233c412811915021ddc19e89d9101a144c0d5898f0ed6152c47a8b7f09b61344166887105a20212007c9911afe33c44c783090016091c60a898b15fa053c5cc80bf02fa01741c98b390e5201bc5f58523081a08bc1468d95130e05d4007859d008e34bc5c284bb16421e740e9853517aa005c5568cad037e0084599843716260124189828704e60baa007c98b0232262400c80e10435002e005898d1495002e005898d0002262a005c987001626340078011002618dc4a6868d13ae262c08c851304fa24bc0f185fd0aa5004e008801d131a002c0078987002a006c5ae88d911a6144c406873f0c6e10bc21e87af0a420de411a80f90fda)) (q (ReplayFast.packedGroup 2 0x262c006800b00120014497800d0012261c00b8989131e11ec40e86350e3e1c340ae85dd00060c02002c991001e24bc27786350d8e0014581801908c1003e1508451066611ec08c899b0dca0c2c18182b70b5e24c40ed84450021000e2d2805703ea0052000c98f002e26244c6898b00021ca400f899117aa) (ReplayFast.packedGroup 1 0x26340008007131500064c680f5131e00044c5800d00160d1420080228003263c006847b00020034005898f048e13da000c9870002263c00b8989131a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808040420a000008040000000000000000080009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808040420a000008040000000000000000080009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808040420a000008040000000000000000080009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 103, 174, 183, 205, 207, 213, 218, 226, 235, 243, 250] 0x40808040420a000008040000000000000000080009000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
