import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc758730c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f82e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d82a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff260)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac678cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128820)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1005f93f0)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc3d802fe)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb956b236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xf05d9256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xff5f725e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd260)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xecdd2254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1328b4)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x110197) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1541a815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x101153) (leaf 0xdd5b3364)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x102169) (leaf 0x1308b0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1942a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x107607262)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x125643274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf15db256)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xffdf825e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181ed)) (.fork (leaf 0x11018f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb7d68236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeedd63aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdd5b324a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12d8aa)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6b056)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x130830)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x106e06262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb9d6c236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf0dda256)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c668cb)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc9d8c240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xff5f73ec)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd1d9c244)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda19416825)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10613f) (leaf 0xb5d64234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xed5d3254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x13a844))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb8d6a236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x85)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149862))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c678c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfedf63ea)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12681c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf7de825a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x129822)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x103e003fe)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x101dfc260)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10760740c)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0x1021e42c839) (leaf 0x125643484))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x17a2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be36c678cb)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd259d338)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x105e04406)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102139) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe75c7250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xa213c2684b)) (.fork (leaf 0x1171a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10de3c6882a88571f2c21544338d561aa40f444318512237a217c5650b3910b631588e888571f240f44429931e1b6c52186d2884f1674515859a82af055c0f84415873227ec1cd440f932a119422a43f78fa21aac2b2851c87d7263c35389610da10f9e3e781e887c70bfc4fe82fa87c31e3447043df8d4e265204ac095131e15044c943dd84e209121eac45113290b2e16382c303c10b2616582c887a71fec0d58800879b263c4b186d08793084434f85f50bd90f1e1278240878b183433643b7842217d431785ec876b264c3b687fa8767221c44481e8874f257c4ca43a1909a21544d04391890a25bc4c742c9859207821c7c60d111217b21c6c677146a19c21b4c0fb01fa07b21b2c9f10d890d864c781fd13c607e21afc321063e07821aec303061207b21adce2b1c750abe1578c8486a70abc641434b855e32021a0c2af18fd08be1178b9e866708bc5ce4331845e2e6a197c22f17310cb61178b9684bb09745c8432b84ba2e3a193c25d17190c9612e8b8a864709745c4427b84f62dca18ec27b16e10c5e13d8b6e85e709ec5b642ef84f62daa174c00b16c50b661438b0c85af0a1c58542d5850e2c22169c287160d0b4613c8aea84ff09fc56d42bf84fe2b62140c28115990a2e1408aca84b72af4145825b155d0af61458aaa85771dbc45642b98c0e19d215bc759117e1e1215ac0f313190ace64b8c9905631dc44c942af98f2000463d4033931a03bc01980f4855b01ec0384289911622340f4405385ba014c172428395c62b94044c089132109f629f899284f72d9c1088b6884bb2e143098b8684af2dd44ee8b76846b2e840b58ba2845f2e4c10e8b9481bf2d4c5a889d5164d035e59d80d71679002e0058b4d16762cf4116800b050a0a1c5a680df15fa2c3458f800b050e09e45a680df169e2ccc59a8b2716362c2c1568afa845b2c444e98b1281bf2cf459d8af313922bd2005c2af01be0a1c587828516020a0c578827f15c208d4117825704ba09ec116800b1c7238dc538400b801629fa116c22d151909ee13d8a9684bb0974552425784ae2ad2117c22f158908d613e8ad281bf0a1c142827904fe0a045918b2516222c4c5868afd15fe2bcc57a8aed15b62b3406f825b046a2ab45578aa9153a04c454d40df957a2adc55c80df05110abe143828504f22cdc59c8b27051a2c7c5868aff055b2bac57189c315c90a365938b11139e2c4a145c28b153207d454d428b846a2a72144c5b113190a1e581821b16090a1613c828315dd09e6142828704f2096c11a8abf15822ae45568aaf15522a740958a9a850f0a04567428584fe2b72141c283050209f4568428384fe2b7a140cac700062b2213fcad504162b5a13ec22f04f22b0a117c257045e2aca12bc25d04ae2a8a12ec27b04ba2a5213dc27b04fa38dc71a8a6e84fb002c53e427b845a2a2a13cc22f04b62ac2117c257045e2a8212bc25d04ae2a4a12ec25d04f238d47198a6c84f3002c53d425d845a2a2212dc22f046a2a7a117c257045e2a4212bc25704b638cc7188a6a84b7002c53c4257845a2a1a11ac22f151e08d412b8e2f1c5a299a12bc00b14e908d61168a82845f08bc11a8e311c5e29a211ac00b14ed08be542822d93122a02005c98514e500260048a19001508ae0048a17001508960048a15001508860048a130015087e0048a050015001e00489f50015001600289b1000d087600289af000d086e00289ad000d000e00289ab000d000600089a90005084600089a70005082e00089a5000507d600089a3000507c64c58987133907b64c48985133507a64c3898b133107864c28989132d074e4bf800a83a325c400541cd9236002a0e0c783000d06fe3c08006837b1dfc00341af8efa001a0d6c779000d06ae3bb8006834f1dd400341a58ee6001a0d1c743001506863a0800a8333188400341818c3e001a0bfc619000d05f630b800682ef17ac00141718bce000a0b2c557000d055e2aa800682ab154c00341538aa2001a0a8c54d000d053e2a58006829b1524003414b8a32000a0a4c50b000d051e2848006828b141c003414389be000a0a0c4dd000504fe26d8002827b1364001413189ae000a095c4d50005045600384d10009044e00384cf0009044600384cd0009043e00384cb0009041600184c70001040600184c5000103fe00184c30001036e00184c10001034600184bf0001033e00184bd0001033625780088197129c00440c989120022063c2bf0009031615e800481870ae400240c1856e001205cc2b3000902a61578004814f0a2c00040a585060022051c157000902860aa8004813f054c002409d82a2001204dc14f000902660a68004812f052c002408d82920012045c1150001021e089800080eb02a4002406f814e0012036c0a5000901ae051800480d302840024067813e0012031c09b0009018604c800480bf025c002405d80de000202dc06b00010166034800080af019c000405580c20012029c05d0009014602d800480970164002404380ae0012019c053000900ae0288004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x263c097850a891b22ec45e85030a010fde10583f68013002424644898912263215bc005056d0e3e108838e8c2b20a4518883088a311444ca40f381e603da1e9c3d313250f2644483c88157086c055445588aa2652226c44d1329180e36c898e8c031b544c745ff8dae263a2fec6d3131d17d60038746866f0cdc4c845f380021d42254c0050f0908ae11584a88be3200c4c945ef8ffa264a2f6c805132517ae000828e8a23000c288421f843e21aa2f4c211022d0cd619a899086730ce44c8433b8676264219fc33f13210cf619e89908bcf082c038443583ea00b2160c0050581056610e81588443088421a4065800601922f2c2110bd907de0fb898e83f307e44c741fb83f6263a2f1c22b1301178640089928bbf1fec4c945c7925626522e2c0091305170e49289948b8324b44ca40f181e22632077c0ef1319113e22789948b7f17044c6451d841614722ddc5c513190c5e2dd898c85ab170c4c642818b7e2632059c31701662d6c06f8b5116a62d742e8898d167a2d045958281162202fc589422d962215ec58940b38b8e0b5459e8b3b045a0b5459d85c701660a045968b1505a6152414182bf0516155c15e8aa7136e2aa2116cb27165608b414040b3962202cc58945dd84d6091a262cd3b098a34f2166c2cd059e07822edc827149620b22eccbd30d062f52245c3f908162434245437786ee078207ac0f513190ae633d82b88baf24342eac8e5149a23722abc55715750b5616a8b4488cf119c6ff45d388ce37f22e3c2d5168d0a0e1418ae68a93152457b45bd920a23922dcc1d913be07722dbcdd9121e376a2dac1250146076a2d9cce9061633aa2d8cc230dce30922d3c84109a620a43c781e88b371a340e481f10b1f00140f6458d98be09bc62e458b986230cc6118c25182e27cc60745878da2263a2c2c2e5136a0b822c0c1390aff1c9c4c7457d927624d44d04563928a264415083948ab70a8423a83948ab30a84231839489c305a41268242879b263c29e83cc862310740b083f084eb18bc31981e884df09bc13a898f0e762632174c253047d0b5e129823e85a314f42dd428d8c2219b2143c169047d0a1648683c484f70d244c842798c8619140f4425d86e60fe41ca425783ea1382117c63f0c6e07a206bcce9062233aa005c2570ab208bc12e827f170609ec16b82d1001609e4142828716c62d445b28b11051a035c5898b530b022b9206bcaeb15fe035c5898b1116a62d445798af501aa169c4c640d7961a2bec5858b211666035c5a442d185a22c6c17480df165d0b5e17480df05ae2ccc5a5800b16c9156611a8bac84af2efc5de855904ae2eba2acc27f16fe0cac199831d846a2eaa13fc31d0ab20b545a5827f05ae2cd22accb6105aa2d1459d8b3d16be2d4c4eb8b5085ab09fc5988b2f051a0a0612d8b1684ff096c1688b1c84b70b542ac855b04fe0a042ab825a8ab70a0c57445598a922be22abc557131a2ae427f8ab68aaf2adc0278ab88aab31ac0038c6c8aa732940028ca68aa332cc3d08cb4899335c42648d6e8a9f373c2058dd08a9b386c1158e1c85b3388c0048e2485af0b4459082d90a920a1457e42d185ae153414182d08a9b152457d454b84060764041899083e707cc4c7454995e6025457a454796a22d4c2f085db03e10fae4c786110e4e0faa2a2c21b03d9150e47a88e289cb156c27284e08a83184c04a86cf03e514fe1e281e883fb07f44c7453791be28ec473445388a62652296c72d0b750f8e1ae81ed008a0f8a295c99512be21fc492452990ee21e40f4414d931a16fc0a685258b9607c2291c2e500a60e741ca80c5013a07b21fec0a903d90fd61fa83fd133d146e4e281da8a33080409081dc8a2f1e543cd81e88a2b0ef41df81ec8a2702d405b81e08a1f0bf418089bb092626320a6c98d0b7e05342dd450d86ba0b7a285c20103f514260f981f9011a141e10181ec8a0b23ec47e82a105b9140e2ee85df1341140646088bd117622fc0f885d70bb2268227ecdb3118636d2277c88511b9137e0eb89bf03b51376091841489b709c40ae824489b3263c22181f289af178c2f289a087cf1f441f344d5931e12d43088961076622b2269c7cf0f1220a2268c55f1065133e2b287d11051119e2338990899b1bb437489a0899719d450f8672899321644c944c78f86264a262c81d102e07c2261c475066d130646288cb134112fe441888103d112f65ec8bec8977308c1038c248973201451387fe81ef03dc4c644b786c6267a207c373081d12d64c787330a6e1aac21e446d88da076a259c60d115912c66f182211bc912be134823c895b36cc6da88cf11a207c207cc0f9131903ce4c689c701e509f631588e2812b025413e898c8957343469044a79af6087c6be449d9c0a1272252ca0308a9128e36d898e89430dcc227449f883a0bea112c2251c1d12761128e0c892b22f445d89a0892721944c943c98c4a18341e4447b86da11ea247c48f0b8112262c2858b0912123e50f85c2891b256c3988982891718c447244898b0a162c2e0443d887a263a243c5590a391216234845288ff1a642f6447b932a120c207443992d610e223bc56b105911c633e8681134111ae6d983c11b69119e6fc84771bf5089670482251c15118630888ac886f21042af885f086d116e35786ad03d1112e1d98924887b258421cc6110da1)) (q (ReplayFast.packedGroup 6 0x308c10c8c248ee3263c4b086110c051dae5a985d116a11da613482428ecb21d42e04307860a0c1c4cf476186ba0a9c180428b88ea0a2a3afc5b319ed1d762d98cf28c3717f451e858684ff23cc473400b86b6186c00581bb1781002e13f800a8eb7361c4428d8886b72dd40948b7685070d6c01f82828e9305a421ac41907e101062ec8bae805f010401784348d8706cc36145f183d208bc2f7c57509ee095a18bc749116906f62b8857503d101260de81a70bdd00c60248030826321d44974031806210d2095c13102560c5a0a2c5bf028a0c5a0d6c1ad0be11d66510859e8eaf17342e789a08ea726340f884f502991d464c685c90a6216fa3a7c8fb08591d363b788b88e970aa42f5435986b226423a4c1ad11591d1e22c84568e8b02840f6430f861e07b23a1c48308ad19ee33d81f088df36ec6de846b1b46369a145c0850e3d096e203846f0455037e12d80df05151d06679873f999233720ddcbd303762f520c0c607116a060433a44b98972264a39dcd971b4d1cde37981f08dcb0a3430886e48e572fe4600471f824e075238ec46508ad1c6661186f318491c3e093839a82fb17fc0be85868ddb2f4c3448bd487770eec37643cd92c614f41e6817d0bfd1c2e308890d051a1b960a386748dbf1b7c37247058bca07a237fc98d04e203ba372c6e513411bf66998d4880e701cc2f342a3990e0a8c64442ab855617aa37ac8ef11f2268213dc27b03d91bc648885c48ddb0ee44cf46e38dc607c2375c26b13191ba66008c168be307042f841579326263429e85e107a6055c2df46e78a42147236dc23d13ce09020bfc19902fe180a36cc98d0b9214cc2df46d7932a1b56234844e8da70fec18846d18a721472367c41107e11b364c786110a7a25ac2c346398e2218e2293c5c90a4e1682365c6090c0518e6313870289cf139c12b43718c7218d40f4436f86e20dbc0f04137823604dc2f446c98236056c2f446c785be27e41714155829e05542df4377917e23040f8437586ea0dda362c12708120a842ad8a0707251b0e091819a8d83265423484528d7f2644234807d066d121624289948d7b00d434546b7853217aa35ac1350bd11ace1c0837f03c1064e2048127032627940ca46b1836606dc0f6468f810a0cda345c2a108120b72343c37b0d0b118c22b467990f621f40f446778f3e209a338c359132119be68a8d308cd73454695466999de3412333ccc519b10c966628cde857f0afc192459b985230f22abcc29188512c62588c128aab2ff4609455397fa3062196c32d17d908d611a8bca8aa32ecc5e5454f846a2f122a6cbb3178915262a48557187d15262a48555185515262588553182912c6258855117fd12c6196854f17dd0cb6191832d17b50c8e11a8323178d0ab6105801306be0ab211ac2ef046a2ed2016c00f001a07d402482cb0059121e34481c30b3511fe31a8873042218342fc847e86671f2c290820b0d4214e4243425b84b60cca145c25b16820a2c2a68b5885df096c17785491685119e25884668c2f12c430b44c98992185a332cdaf1b8119866d88dbe8cbf36bc6df46579b22368232acd911b3d194e6af83408c9f34e46a7464b9a6e353a324cd391a99191e69b8d4c8c8b3434691463d99ca33ea319cce719f518be6738cfc8c5b0acc66842af98920aba311cc4b055d18866108c348c3f308461b461d97ea3022005c00b17cd186e0058be486672d04177425b8666096c58c4333962a2cb216cce1305b10cae70882d8863b384c70b42bd9c22385a059c0b3179d09fe0598bcc801702cc0058bd081670af418e8333065602cc13f8b80857b0af45dd4619857a2ee216cce1505b10896703822488cf37dc23346179bea119a2e9cdf30ba516366f885d28963373425844c99b9612c21a9cdc706a50d2e6e2834a868335b41a043319ad60cc2253cd69094e13246ba44a7894e3602159cc9505650cbe649832e864f32441934325991a0c92157cc5b055d0bce62c82f285a7315c16942bf98a60afa2abcc270aab30442a9cbfb0aa32fac2a7cbd7065b2f0c191c23517610bbe5ab828a846b153411a832d06462de45aa82ee846b08d45d2454d967e152658a8b2885072aa4141435b954e0a0a16cc35b05b2153471042d985b238a21adc35b0a92153470f454985b2389a258c4b11bc2153c6eb44b1896237aa1a9c3531bbe153c6ea4353896237a21a5c34b1bba153c6e9434b8962379a1a0c341099235e21a0c4a71b090cc619884c91aed0cc62538d8285670cc41a082b319450d062a98cb08663154465f432f865e0cc41598ca08663154c657432f8aa232f2193c327065e0acc64f432f8aa632b2193c55119750c96192832705663272193c55319550c962a88cb8855f0abc192858d18d10c962aa8c7685e70d4c179858d18cd0bce2aa8c7485a70d2c169858d18c90b4e2aa8c72857f0d0415f858d18c50afe2aa8c70857b0af419880b316fa0c9a15ec23517510a2e145832f064a0bcc5bd428b846a2e9a141c2d30a920a0c15f828b057a155a249c87d0bf21a7c2f243fd9322358c1ac8d6486cf124c1b3898c851f0004172805307fa0a3a284c509131d01c6105809300e1158e126812703b5146e0b482e8822f08441b8811d022d146610580ad012601c2285c93f0ac5140e10081210a361462272c1f509c913761df84dc8a03) (ReplayFast.packedGroup 6 0x240e10081da8c4b02741ce428d89ee0a322fbc3770ece22da0bbc0d101fe18942fb860b02ed240612687b680db01b40fc48258122209247fc61303ed23f610281ff133d238e04880f891b70c7c4c848d9802e004441a45758f3e15d246bc641049a1882099c98f040204cc0fb48c7860226ec17e48c58d3e1a840f448ab8846013417b43c784de1c9c1e348a98ad20a22453c7b70b6a07b244fc60f0bc91bae37586da8aeb15d443443d7921a0f5c472489d932a1f342e14657989e098c62640b38cae02cc44d8bc8816702cc5f0489b97a62f544f78bc08acf36cc3e58db489cf159c27341778cf21c120a5c14b02ee07a220fc41f083222d2419c53d02891b563c6886d121a23cc474416d932a0d7c36a403182da00c2207c40f132915be2b7857303d120c60dc81b5133d02ae0f685070106017e418883300be02aa445c8e714722372444c9670b89221e49f8130838704840e1819a90fb157438144ff83b61edc04f835c809f13fc027898c90f7184448688ac90e700fc12b486b810a07523e6c7cd1325139606d84e4851b1ccc14648698f86215c41344e584ea139219ec991067a271419f48678f3a1e7c219486591ea2186486842c8c4308fc4e882428c3f188430f8c23184a306c60789f318191e16343846308a10ff63cf88de8683093c123432f87fa0cba193c341065d0b4e16983268caf02cc5f1432f8f0a195a159c7851b390a8e19782a30566334a42fc32f199d1fc61978ccc8ac302fc2b0898c8af702fc2bd898c8af302fc2bc898c8d6714a43594403802a100a3bec0db019e1e7c40047658aba1df2347c99108ea1a3a0a6c765132902be087814c806302bc01843cd879a263a09bc15b026d0ab600682ac86ff0dfc3f8462989ee18a22b8c7c50ae11f2e1e887ca84b70d5412d455186b615421fbc53b07ed03d64c6809101e90d861b0898e8c37186c4c748598c2618440fe826b131d213e3cf879d03d117064af85c081ef263407b89d101e1190e4c682710c85101e2038401133d212e2b587270d4e18e2198cd5b06612126442887f089d1d2e206822a8d6707a4117860b0d2617e2201c6b30e950ee620183b9073913b635b81e089d713ac27682dc8bf317e42f2484790fe2652422c31703e10d861358360907f1d9c38581f0907b093c0ec47db8d2e1f6a343c37906f60782342c6850d0e0de40f0483b817602f40f0465587fa1952196c323065a12f40dd8bc0869f0d3c4c8483982360d7a41ac35f132103e64c680f5137603e202fc05f00c607623c3cd45094f1e1c6ab84a68ba3041c2e8898c906701ac03a81d89063019c03681d8904b008400c898f04d61422411c5a11436168a33dc67f0cf520863188711103a1c0a40fc67113220a8419a481d8d4a1a8c0f4434f9a760d3c69e481996a62d44083876b1319205e406882710ae264a40ac7970ffd20466748a0119d5203e413880d8f8e264a405c4fd1b4e364c6cb4643809a03c2300c643110623720cec19d1372066a2ffc98f0a6a1bcc2ff8a330c01202631b890d11062392403c7fb03d21e7441342bb92160aea402c5650a421a543f9480382c6059c0f04801921a08bc46e47b783aa01a40ed456d8ada1eda0cfc1b7033d1ffe4188a2f104d141e10085068ffb263c0a2817d02ad10e621c898e8ff71f043e281e88feb1e743e088288fe71f1429d851c8fe30c7c14a82c30e95162e619858b181a305a3f7c243139a08f23f5c37711691fa63e188570bb5123e247898c8c5318a427247e784a6065a16fc2e113ee0b7a368c3b30da1071e1fc850c838b07140e3899e8f970f3c0f688cf0f951f96338882c8fc71e146cd47e193ee0cea3efc0ef139603c23eec8530bbd1f6e4b1892e8fb30a7c0f647d78e52161a3eac8b7146a22c23e9c3ff007a0652286c2c50a191f3e08f81d48f97000c0f847c98542148a3dfc76d0be51ef649f892e83ef263c0fd89c703ed1eee026898c8f73046c12f81d48f6f210441447b5823e0e523d9c8270cee1e7422d474f8f1a1d3a3d8c86f0da3257c49743bf82460efc1cf4061856a018407745718ae21b42367c9610b850fce1f986ce83932f4c5ea81c3039207b2292c5c90a491ebe15083f905b91eb60ca8099032d0a064c68281144a0b523d5c84110551e9e0ea809b03b11e6614d82e48f2b031c0f646198f2e1862250c99508c612823c9c3f90ab51e3e14e83928eb7049c360c03502ce0652225c99512c2112a0e7c9950d820e140e746c1932a11a422a41cf86be1b020e5c1cf03960e52329c4650e8518b623483368c33216c2bb88268b6f19c41b3883087fb0ff4329434b8b6e0d2a253c3fd094d0d6e1ad8618857f0a8c15f432785460c9a197c2a3065d0a0e151862c846b0a0c1ad823481670d6c05944b186b60a0c258454f85060d6c2a7454986b60a0c2a4432d86b60a0c196432386b60a0c19142ef86b60a0c17740df86b60a0c06f461d80161872264c5b70991119e2db84668c2f16dc30b43538b6e0d4a32bc75b0cad19563ad865486630ff4198434187fa35841a047878eb636323c2c75b1b1d1e0e42585e28f0304e42f4477f8ae21f44413477d8e1a1dd2028c19500a2066a0b9c16f02e607823bdc17902f60782213c409032a00f401f84268ef312ec618477791d623c44d0414d931a0444279814c8eeb1cb431d87028ee7))) (q (q (ReplayFast.packedGroup 6 0x1d442df814506ee24ac45b8609147f1d9c2924a3d8a0611a40554a3b81720bfa4e4c5650ad207a209ec13d03d12056429881484870934121418183022722249c60d092528e6231835f10911c7e232871e8de714d43794a358d0e267225ec4bd0aa5166e13586da896312c425d859a89a31e3442b84d0936f215c0de882c930f25ac3b6888110f5186e4c7896b0a7a1ccc308861a91ef33d44db4459877611623c1c25302c6261a38dc8f70e361e0a22cc45913b528ce5a9810d16a128c63cf879d0d65276e1ce89db072d00b605e802c945f06dc03246698cd20afa2a2cdb31b6a12b41e883cf0a8928ae01d897a944f02bc0f8497382b625ca512c03505c1243e487898e94470f3c1ce4a1f8f2e2812159c2b31b5519a62e9859a87330e64505839289eb330466a85b30cd10a0627a8280829305242ce47cb91a21f2a174c51305d1287666e89fa943309ac492426784ce091a4bfc03d12fd285e11785d4942b10243604a13988a0bca4d6c36d0a2a26b2508cbdd136528164708a5f11b914a6294822f11c9280e0b1811694030c0c3cc478182361e02243c48717a927f620489ac93f733cc4db47e7807a1f9a379c6f30bf90c4e18988fc85830c0c16049f7939a36d24ecc1d713b207624fac11b13c927ce25e8c02911f223c47045d3897a155224ec5d3093927c63ab85a28a7f08bc29f49ef811216e24f6c5550bd927a667989b71a311d763ae89b693cf1b9442249e5849a05740ce49e38d0e1d6e126875a85a7310416949e18a0e077a4efc03b06120b824eec40b11c909fe436827e8e831d044db49d785ca26e417149d588ca049c2048687072915262a482be908b060442249d3910a21b44e7c409133927361e783d103d915be2b781e909f2095a3dac4650f6919a6333866893971db411749c992d620fc43d46958d261a540f447df8fbe26324e3c78d11d1233e3b388ce938b1cbc2e249c3812207b24e0c61303f91dd608f85e88c17116c3ba45e58c1617924dfc9a10e42266a467c8cf115d26ee30388d1125525d6108884e8953233c25445a1978225d20a4c1490b41269e353824d047d25de47e81f68e83335466085b30e8116c631b860b0b6125d62a784bd008202fa3aeccd5199633743ae486390c617123a9c495116d1a363a887528d131a2434681f090e7098c3888998842b308c10a8c248b77149405784f3144e16ea10cc219134e16823a3c47d0e8d20be12582650485183e46488cd1341163630781e889f713ec439445d8b1a127222cc45908ba267a196c55f10ae20ba05fcbe9017e0cb2334c9750cd119164ba8644895725d42554235817e08d2258c0bf17d212c22a7c0bf0a9d152605f8be90a910c8e05f832281bf02fc06f44bd97d212f230ecbe90c39002e5f4800b17ea302a112c977044912764bb849c936f25d468449b597d22fca4d9cbe917e126c64ba8d0a935f0b9402980c50a0d26b60938465073d183e25f860f115906663038199125526ae30388c112551b8e37086e2805b00d401649a9812203c24d3c35905b9269608e85e8934725ac43d499d824e11941ca412d825a17a24cdc56b0e052666090819d013e076a4cbc007133d262e42d87971055262643f85d68aaf155c169466d8c2619b24c3c03d1301261620588de930727fc16d4981823a25fe20481949233047c48c40c7818e028c0f6497d86ba1b1a4bdc40905b525e609389189023204466a4977932638044b68e0292eb33fc4068d008b8f265443f85c68433168450e85a4842b086410a81ec92e7047435a4779931e303c60d8778927b265449e844c92e30e744ef839892df00ec18482de8a1b00ec286496785421a1c01282dc92bb1f8c6d54959807e0b7213ec8fb04f9254631d85d683bb0d5c0ee41bf8a0606fa2f6c59b057d13060d589930ece1f542f6884d0981071e0f68039038d2536150894c929f09ac41d86da929b118c1ce494b85420b920eec03905cd06fe28381ed010607720d3c1a7037e1f524a4c2a10725251e00c85068e1f09ac0b482530162126c12341c186e6119438741ab835607043ea44b993261d9c3ea81c109711bc642e86f08be707a43fd85f2928b213c46e42ef817e263459d876b064508b628381fc835f0bbc05fcb11162608b405f898c834b06940d787d492871fc467049418f8e1282387c3fb0e1d24f6505845292731a6434d81e8841f0d74107830685df0bbc06f876b167924ce23a83fb024e21e41ba839a925722cc52488b48d9b263c39986cc850f093414349298b461684411803f04c60652175c2a10d160bac16d492785a630b46204925849a091248fc36d0ab122e630888b88caf0934093856300a2066c3db809f0a2a1e3c0f64139823a0e52035c33700d60cfa08bc139022d0b4e32b82d2857f195c15f42f38cae0bca311c6570c450abe32b82ae923b11d40938393140e0e5248dc46306da0e72454c9310ead0e461ba83f907e10aee4c983910575117e42084cf115220a2115c45f04551bfe4c6804d0dfd21e6093824d00fa0752395c9950f86170a2fcc55d0e1a1c0a2d8c8790bf1162e618858b0b621caa48cc47503a9223e205888f110a0e52487c4bb18591a064568a5d115d159e39986110db90c3e6d98db511a2159a06bcce919d6035c187467d8cfa1a041d04905931e09ac0fc808d03e5097612e83f90c49) (ReplayFast.packedGroup 6 0x1fa133c24904cd145e13c851685ef034417b48738e1a21ca080c101116521c634e876489cf033c273427d86e62214486827c8eab21c43aa491582d2291a312c55d0c490c4616283108e6b1a4439a44a5922a2712226c995094a1132301c92d132914661908518876b18d41da4073815a01ca251c98f0946180a018c2cf00611c6e49d871a84f709ec69d45c18b82265200ec01d0032072253fc023003e07222a1c62b0a85281e3e886e6929311e42858991140e2522004c85d1212002253ec40b11c11d161cd87450335229e093824d114d29ee1bb81f10ece1f5253ac12714f514be01d8a748a3f147c2974a7b8812156a38ec4650e3a09340f34a79932a10cc2254a6d94da264253bc5d1139929d618486c6843b087426248a9926e22a202fc05f132126f617f89bd0601130e4c882a10985017e2348991010a0cdc19d87a70182017a539c2ab096529c624d83730da505c603e81d4827b05c409e41b3853e276a0acc201036605622fbc36b03da145414f82d884f734f41a7827a82230454088890d0bed0b564c6852503e214cc16a4573849a25bc055452d931a13dc2b9852c8e8b01443a2468f93220a843474a6d852a0cda3c8c08303ad139e3c8827909cd299e47e81da94cb21fc53648e194ca2382455c423009a299c45547e787fe1f9a116c22d131d146603d851892970fe44a549d981062762537c7c5102929b6485879711151ad612685028a1f0d9c28789bd05fd05be0b7811f0d69131e1b384c70ffd28ae4798536903711a43d344b39106243425948139026206c4d0491790da245a3dfc30914551d563aa87be90d719c442082e48fc31dbc4c947bd921a21fc3a743b58d5a0e3a18dc69d0f79097615281e080970a8412e402b809600ac078431590ae0ed2107c2010406083c18a831b03d904ce09981ed06ba0a9c463450d81061f844ec401b87fe006400d850c8307060c16f42cd810a1ee4166448d84be21aa032c1c500c90b36166848c80e7023c0394a6b87f604e233cc93f0cf224ba291c06b0a4529a649f87b18f861ec212cc25903b50dc630683708c7318e44ca4a6793fe0be21f0c3e114cb298c46f4a478c82245e48688e48d271a4c2f247e1932201d43f083388b1730043bc8c1d0b151eae3c687aa8c47094c31147df922e1f7a19cc07500d20ce22b7c55f148d145e28b856e94c31a6c28e42b5856a36ca297c52f0a39297e006835f00fa179a2f0c99310ae1782367c9950d4e1b3a51bc9950f8614aa268c8410f861342395c99512be1caa3a4c3ff0e9118e624183d48c4b1cb431c40a1824a02841c942fb8c4a0e52050c0a1012e06c217bc3b3113d02a617d80a905ed191e42b8144841b12ac3234205931e11f410281f882af0c0c184820c828b05140ab4a2592ca1d5a43ec36311f9177e35881b0891b00c40f0421391b6100a106c213041911de4c7881d09190fd618383f505c9017e283805f03d9079e0f381da86331c4443e41c78402071a023c04705f5071e10181c685db0d9c23b421790ae15dc2ed4213842e084c0f6407f931a0bb418c835c80bf01fc02f45398a72177a471c2b10ede0bf20f9c13b03e50c461ff831091670ecc3df42bb931a03ec471414b82960aea179cc2d05e5223e44288dc8ee722dc51b88b28ee309e450f46c399ee1912125c24b0d85161e44788dc82ff21fc0bf414f931e18443728587029e180a21ec0bb0db505fe4c789610c2210f43b886e5029f053c0bf47198e321dcc2434a1d858e28922f0c53d0bc125a666a85b314391cd6393863b14b5171642a89690e6a17120bfc8b5062e05fc0f84a5d849a188216cc3fb024e11d41cf4225844a0b6252dc70d1335295e13784e08b77043c2dd4a2990be3382382c04f07190dc61b88704894728a425149d182d20a1c4e882428f5b1eb40f643eb8e5a263c1f586110dca2584298884494a70934529432b8c220c5a15ec2bd06551f7e30887de94ab181c4574a5390761772528c98d1356215c49585bb0db20dda521c98d10ae290a506ca0d089d293e06f854c948b33dc4b9466b9a4a19aa4dac0930bcd1da60ae876883b311a404281d89363057412147df92d61dbc3404045808a01923c0cd351a910c6604887de8627215c2bb882c841f23f418c8312841b083c1068306890f121c5e9468982c61e02311c80304890c765e9868917a905de08286a902ed0a8e31182a2855f0abc15142838c460a0a112c22506390af611282bc8c8b26c432249b39362347a4b9c9b11a3902ce05989b485e7311c179494797be26ca258c4b113291f5e52289948f0b1e144ca45f1909e17c215dc48305751eee429836710ae1eec17d44e5819e1392201c01108051cf61bd89728b631a4c2d846f18042251a307c73d0de10f5e20583d6829703fc06884be818f01d406341418282052a016c167005912c6234835f08a10afe25882be892b1a1c5224439931e1a9429d8727087101e603c8518830325ac0c042b58c1e36d2086c045021a0ad2246c98f0a7a1f5a10fc48d043e12522f5c1e102bf0a942f5407180fa01c20adc15f02b607824fbc9f71b6517464c685d1135129363fb8a4c83f71e5c46e406383e6018c0fd49c592ca27122abcc2d0aad29363fc88b686270c4c2834a4b9a4a34ba2ddc98d022216ea523c85710592916231835f089d290e4c6853d12d6)) (q (ReplayFast.packedGroup 6 0x1dd408f81db011a0d744eb402b80561c3431d8735131e264c147880d06be01d441685210d361b9c28f81490b3a296c3fb87f9007e021c04a898f088613642a08581121a21fc4564087889a2a54241890d041e21b43ba8613010e0e5c52a81e6841f243437387f90fee025415084c1115a0b841078858851f1fd439a898f089e115c3a1869d0f86059452d8829105a24344248a690e421cbc3cf884d125e13041ca839d0afa04a446483b5149a27120f7c80d102a264a0f3c8cf03e101d6406835f12ea20a2015c63b132201d4203844f00561e7c41487c3132500ae4c88407089e0b8c414879d08b6264417187e506ce0d44150845702ca264c01582111232079c1d1884e8057078420182ab02be0a3c43f899308ae059422d899104b60a842138747090200ac0f789ef0fe500ae21882a10112147404a83fd041e07fc01544318b72083c0ff81eb0055109e21c8992851f12cc427407588621e7c213899105420d7c4c98919103e1dd408f828f0112076c388808d00ea1672213c44f0f3e1e7422d899105420cdc035808913260a3c38884270e06167418d803f12f910c6414882b14b2264a203c35f06522462015c507080e00ac17043fd83fa184c54543a381121fcc4c742e3901a113c3e1899280eb0d7401f82e280d307e4034807506690c6e096857e83430a84172894b14f904664c8887f121a096c15084c111ba0b941f8841b02ae158a04bc9930ce226441508579051e109c10883a3108619c4204899105420b74275809704361ed410887fb0e220a842fd88f5031e269432d839f08620c6c49c87030b020684436872f02310e8e48c881f0eea047c04481db011a0d74172894b08162a643ce884f0746116c1fe43a38fe6263c0f383a308a9130620583f911c90466260867a812f0a84172835d0232269404b839e89172644227845700d61a740b288870f91109e4c882a103c20d7c000844f08ae01ac43f87c308b6059449782a10d16275c204818f06ba0e7c28585b4874721fc245428f93220a844eb8409051e10241508211023a269409c87fb033a0e7c30984ff08620c6c49c8a5b0b022a84436890d11690a3e0f0835f0002113c035828f08b61f245348998863721dc309831b089a0e8c5508426886305944af8454884f1db44584009932208ec11b8579045200244ca8463089e264c406831310ae085c413879d0f3e0ff42138991132608440f485710112148448c442784762644004899508c6113c40689930626085c338831f00ba1af40f043fd84b60a84338899508c6113449c881d131e12042a581e702da009416e86c708020c141ae812514cd079e3ba811f03cd0a2e1ab803d0d1500264c8887108ea002411b857904520a2c4bc81270112020c150840907fa21cc10c43fd81120a84204835d10d624a21f9c3f9083a0fc21f5c7c30add0c462b7899283970b941ac81ca8433169410c41cb85c200fc2c2859e801300242058991047608dc114831110e225e423a8127011201642b181cb07d60a8453a86f90d4e0e7c47a8427131e0d644d743eb90fe0fcc4bc8083024e11d4205829907d6057c1ca839f11e616d44b781ec87e711d42b1897901060224093840b12de0a8453a839f11ea22842da875b0b8e24bc1ae81ed03c21f344eb8005134a0d64292871d084e1bdc36541cb810611d420588fb11e61d1414f81ca87d7236c44e431180122644093840b0b9e17344ad89530eee156a16cc4ff13ad002631d8229047626442bc82370862133c12d800910fe0ff420482a110fe0c441f983f1121a106c43883eb08ea0b642b184d3135d0ff647085bd07fa1e7422d8a7511521ec44c944d386a223f2267c7ab10821e342d685a909a6133c27381e904f20a1436988e088632a3430587ab10821e342d484d3099e139c13c84308c172a3420489910542277c31d860b10ea2472305caab0e1a182a555c409054225e423a812701062aa628a839e8c17237c1fe879d0c152a9e318887f121a23a244fc4bf113d0a4e149815e8d97263c37786ca833f00ec0cf4aa58f6e1d12551c69b109d04b608c812c9543118c2ac82a111860e7a12bc79f04ad2a7e1be8a8c953b0ffc162896e882b118c4e68a23082a048c0f64a23853e288a4e8c2a10f7d207e08f84650f6d106624d89d080df008401182c506ba0a9c20c88c680cf01bc0338107103e167a52ac8d114a92a6e3c68a988e1709bc138870a953318c44704315932614f44b58314952f239c13a8a970f3e2382473c8810f3a239a54bc275097e239254ac9950902265424b84549527263429e88570e5215dc2df4a9190fe24344724a8f8c5624344724003898a000c13d4a8d87fe0b1421a44dd931e25ac0a7408f80ee023c2f341b389ba06ca545c90d11592a264ca846306da18e23fec993131e10cc4b187fc8ec31d840f644af921a0ae20b9c173095d2a1e20583f911c12a1648588dc9483257c2e08a410b8519ae253866b1a8d04ae29e812a8e0315ec3808244941b26545068452836707b428a81b2950718ec48b4a818c56245a523c24d048d103e0b2840e836309dc02681b0938b1b9c0f445a5807e16924b6c25f051525664ca842b0a551e4623a879082cb25b44c9415182ca05442fe493b88ca158a496c98d0abe215c24748b3858a25622b9c6b50ae50fd616283f486e303441b8407f85e2) (ReplayFast.packedGroup 6 0x10ec259860f082a1fb410f45a590060a543c285a182ca10ec53943118f42263c24184d30126241403b418392de098c0448a21147a11a4181818303a90a162d785ab050901e64ca844f08d2264202fc98f0b32017c03c880d0621017e4c78995016209ac02f870d0c46236407e899080bf263c4ca859904c6264c058856f1322203402f40fd86ae0a3a02fc3571322017c04280fd006f00dc06943dd82ba0f722cfc63f0f3e17ba29acbc10bb214d2229c58b14250f563c5875483b71f1c4c8846903b501de19082df0bce01dc1ae41db88a6283c1ea410381b6033c081409b8242026c0ed40198032008405545818b4215522bfca9d0c7615041ec896e8af31c2438989a08adb18dc4e345638c761b522adc76d0be5087610e827a83fb07f469d425593261dbc3ee422b84aa1244206822a8703264419086be826f0e0409b454d932a113c442837315091156232836d08a9152e317863310223382201c4030556264c43689a28a9306bc2a64541921a18ec4ee4539921e0b4a29acbc91421147e3ce8371109d147642784bf01191446442837d0fa913fe16f8799007628f2275c87f12a1139e4c787270c7605fa26cc8b114c622ba269c84f04220dfc0f04087858a021a095c0db131a1ccc2f888570255133e421820089870b2c3f286bc894f244c50f449d8cfe1442245cc1b186111ce100882d0f8a213a233c56100d229643d544398f1a080221ac78d1455027e479809e886316844f642d1931a1ccc168442790da243445a440797f212ec2a44401921a22e21fec08d0eca11fc551427f8f1a09fa1f8c83710590f663d082c514090b6645f88c10d190ade1ec899083371d9c0d581a7056d027e01e840b05b1026e04d809f03350d2e52089948053335442f8ce10c5e1d7c25589731a66193c32a865f1a920cc43f18dab1b760d4c23382bd093a0d2c6db8da71b2e129c6a280291a5d006e1ff801b140207b21ecc7c30f8e1b5a1a2cd3b1a7a0d144cb881287a720944c7439f8e220e7a1dac98d0e5214f432343a38a7a215c1e9439f8c62266a1c5c1f10dc60cb629a86dc82fb263c394853d02f90b664c182d886371f1429c42f5932a120c226429188e61d2a09ac1350d91057e148815e85c734ec1a28d3c85c322141ec8984808f0d7421180470ec10b761ae82a705f9007e011801f02421ac44f241b7836e2792081c27902050b66205803d05b90a3e4c8808508d229b212dc8f10e26210c49b85e28477241c47588e481af335406b863c846f2654356872a841f15bc4c8867112de11a451e86b5041d08a64ca86af146d085e44a892a841f07ec3cc4209931a173c42885be8053332401442019056296441441e78e5a16ea0d0c7fb1029047614d89d681e32594398890910c500a64b48d1880130024078899506f20dec41d898d00521d9408e405d93220a84505896700ba016419b411d9322265431280a680530024078899506f20dec41d898d132626442bc88570f560a84114823b04b6282c0d0880d0f8224f4014835906a220ac3d0879f023a24e440e898f0902079c0fd82e1004a21e4343402993220a841bd8a0b00d60cdc02c86870052259c0fa8025071624e440e86c703b6263c100835c834326442bc88570f560a8450588270fca1e843ce879f023a24e440e898f0a960d7436382e5004a0e2c0d041fd902634f20fdc303061202aa0f3ca0b0716100453341a182e21a1a078c9930af203c402e8059017626343e18857105a19c42614149921a26aa078c99300121f0c07889930f8600242bc885710d2085c41686710aea1ecc0a4821106f625620a4c00913261f0c3d0814903c21af44c840f1931a02f434380f10a5505261bc852a825b049c02840f18d5e1ab400480bd06ea213c078411d8f3a1e7c49c881d131e046609289028207242c0fd40f1910a0232053c409141621e44f14029814e00a40f04097824e25fa046c63b121a2372004c0090f42264453a82c50c762434502407591f62a6a033c80f09422642015c841132225041964009932211d44c88579045200ac004806700ea264a043c3f9086901d64ca87c3146e21fc367869d0d5a1abc4c7884f10522a9c338854b081623d43e440678af21eac0348a59132500264c882a1001226344c88237045201d441d8993134a184c08e840900ce04e41cf886d118624344954075805626544c882370af208a44c987c300ea28dc34e86ad0d5e25e42d3812706520b640ce4075932a264c3e1815f146e21fc367869d0d5a1abc4c785a7081215ca034c78d0ad9019e4c081170076263c39a8aaa805715e401587ab0f1a15b452c8992805700244c680b1017602f44c8823b046e08cc2bc82290542096c01582290476264412d82a10012263405d80bd016208dc11985790ce218ec04b879f00ce00244c68229046608dc11d80bd017619c431d80970f3e264415080750d3a296c0d0808713220a8403584430e4e263c0488068810f0d7418d835f13261f0c204848a80eb00244c68229046e08ec05e80bb0ce218ec04b879f0231019e226844f06be203c03a83670f3e2634043831b0f3e0a840d0835d00ce21b4543813880cf1e7c0d0836705421c344c6877d0e6a10241f888b3131e0bd403389a8810f296c348898f025a11f424081a106ba0c1c04881030412190c07881fd009e24343364075903e)))) (q (q (q (ReplayFast.packedGroup 6 0x83a035c06b03650ea61d4891a8b7b0a84231806a8b5f10244c8846305421efc03584de866f26441ab807b066d16b6514859e8b571e84046434d9a760d3469e44d39992134a2cbc9f30b2d07261a481c889a7114c26945a99216180209cc37b0271169e4c882a108c60cfa19bc9910542118c19b439d8d0e0e722b8c9df0ae21efa0f9c1a1132501864c7827703e5010e03080428b4b263c60784bb0cd1168640e898e8b3f16cc5224597982e165625d892680db26344c7809100d9164e15082e68b1f021431645858f420d9c41345718f4219c4414442199921082036c06d01f115b62af87e8864b332c192455587f62672230c96108c1154e4c688570aee1ca44194551921222222a7c4130ba62064243454b848a27ac120422d931e270c1164535835e14d45d7451f84062762269ca4509a6204466e412d849a04b2142c3030509091e0b4824d048d00be0bd802e83131e7c44f884e818b1ac40c4829f018a0e4a0d7c1af1422251c44d85488a2f059424188b689ff11f4240830681bb258406e44e5897a249c16984bb09c913e64c68b3b0ed6153a04cc7e701321f4a277c009048d105620a877884ab264c3e2825489cb30342e9446d933e23f42364397873627e41cb44df929a0bec3ca438d931e303c25d8c1705e5037e06f8a11128e226c52743638c3a0d8a180c00b082a187c3bc838c846b0c0411a44d399f225ca253ccf91365123667c8644891733dc4d9445590be152a229c85f19c510ee3f8854a88431fc467142d3985e0b4a059c0b3180910560598c06801702cc00540bf817e154a209c0bf0aa9103605f8c02835f06bc2a8435b835e0d6a06fc0df0aa10ff643683fc876b0ed44c941178d32045a073c0e7132903a640180e887e722342b64371858a0fca082c10506e10fc631387210e0e1c0a1f1c45513290e8e1d1899287af0dec4d242f786da194a079c6a905ed036e06d80f2802b004400a422b86aa08aa18dc99310ae0c6a1e2c7890f821d521d8c78d10820f9c30a43ab8f4a14da1b1c61f06c50e3650982ae86c7114c15743118c5623ec3c688de861b18ec25342e18f360b82180c0df06b50b8627c84e481f7263c60784bb0915020607d808101a50aee2cb859e854b14f44b58566850b0a742c242638d461a9428e425f88f21194301421f90fe1df210bc84f11d1010e02181ec841f21042b58200840b004c52f4147878a183433a8147108907de10d89f683b7021423487b883a70dec3da4037891a097c09081ed06d200da0e6c8ef0b79060e40c8a330b1e151a051c0a309bd05fe4c680b104d60aea080c99506be1b5a079c10508560402072c0e51329015618683008087010c02a80f2829727ec47b88110ccd03f607e8990828726441ab868e827f24340bf41178c6a17e200ac015052e2752076c84d07e103ae162817507e503a608b81e081cf258c06ec4330b8503363ac85a280e302ec03840cb82ca257c2264065828604fc1c640278dde081c4c740199322009c4c98a2d01ce263c01380191226264c03280cb0f42186453787c10ee209e42778a74819710240138a2d0032263c3868079132a098c234850303f613fa03cc359131501964ca8a2d13161864537859503b61f0428b860d029500664c780270e1a264c4ca8a2d04c601e442b899108d2140c00c81fb0306120c36280e700ca20343e087c50c7209e40658885131e103420282e107ae1e8446382a707620f8c0fb80cd10f9032e065890d07b1032e4c7848308d2140c0fd801909fe25bc1a880cb026610841d5841312ed01964c784690a0607ec00c88270fca1e844eb84ff053610344dc83e3147a03ac06680e901ba03b41b1820500c9060e013899300f226544c8898f0e1a28b413186fb0df2126c0738183121a245c43683d9140a102c3be820f0f8a1fec28f860d042d060e0c18a7480f3263c4ca80270e1a098c4c989910a0611a40fd8857145a039c03c87c7101e1f943d0840909fd01e64c780270e1a264c4ca8263132228b407380790307140c23481fb024e1024150837906f605c450e81e081cf215c3d540e586fa0bd2071ccd50b6618f203bc29d03d9017e1588752804f2654131802702d2126c3104027932610244ca898f132209ac1318027132a017c03b85951322157c07188d901c9009e2cd843d0c42009c0b1849481cb004400a89950b3e0dfc3c2843b02ca005c00a885705961684155831b100d038e4ca898f132209ac13180e300be16544ca898f0b3e21042c988570abe098c10888070ff615c43ff87a10d72083a071c83b048a059c401883500e101de150899080bf157c42b8473101226544c7855f1316215c3d5802d08e6084410087a10ade1f144c8805f04c623540e9840b11a625bc03b80e701ca02ec41d84d30c1a24ac0e68285132a26442af8857005a08042b787c500ee02ec2698473042220ec14a80e30f4220340c18165043e12ca142c2df05fe00fc15882a5096628f44ab8965144227c210fc3790555060e4c7826b120a07e4378835c80ef26544c789910abe08043d088570f56102c4b788d303a623542b787c10f8a08bc02f802d08e62034135826309b6166c1228183050a168c01f82df060628f438a83110c1a24ac2d2898f132215bc3e2855f0402215c3d5802d06221e8416f830b0b3625bc239880d012601dc047890502ca) (ReplayFast.packedGroup 6 0x184421683470ce903d64c6810701e906b63b68460834f1d9c0d384a882c709ac270405b824e075a014c0290a9e2642014c993052e016c4c6853d0e6600a44ca861112d62644329862b019e157c42b892d095e1d44292883f096613643fd81ac80b700a414c899511ae016c232836d07c60e94093839680b7264c14c8029132a0a5c4b58611121a11940938015049a24ec0ea862102c6200c4a7805b087a212413786f313cd0a6614b8029132a264439382a1121a16041cf86a504c62a5c0fa877d0816074c51c4297805226544c98299131a0a5c4c888410f1a15bc15b827d014d0a5e4c78029132a0a5c4c842998052263c4c98299132206cc13589950b36090c21e80bd07cd0a66014898f132a264414bc465081209342ca42418f2e193a0ccc47b132900a6014854f1321060643f890d146e219c4454029830200a44c98987121a0a5c4c98029030206644c3821f0866119443f8963121a184445a8127049a24ec20487b703aa17fc3e5808907360fdc1bd8379045e20ec12084dc852f263436684b5086608bc146424184de1c9c12041998052039c4c941818052264c4b187c3056a060417b829703020ad417b88db03310a5e4c688570abe1ccc29e8145052e18ac257429786da049c1268689142a20d20ccc2f706da09343448a530e3e016c4014181932600a44b1887f121a087c19581990052264c43f821f130e10cc4b18181056906664c688570abe1ccc14c86430ea206640f841818c22243449d8409040e0a5c31d8727065a060215ac9930052039c2a7899081cf1f0c4c3887f043e039a14cc98708660a92014c99317f22c9c29a8c01131e303c25d8c170052249c61c81b3131e0a641268465081216544c84299964e2fe4607898f097614d46008c170052249c61c859f132507f659384e48053264c14c87c300520c443c6845e805326442a78993131e2fe4593853518020d6c059858b071a002c1518299057a33044c88d110f8611943158d9310fe243446e84c10f42151c43f862b121a23743ce8a9111f2073410f8a651b461f0c6e1856b08b60e7c1f8872f03fa354407682b51a4a00a22a3c54710ae157c3f28a010ae5151e4c7829713190af614c8993057a1f0c188878d08bd114e01d8592857b26442a78299198233245fc8b270a6a30041ad80b30b160e3400582a308aa114c2a389911a22134c23a898f0c56370c6c98da310fe243453288dd09821d043d08d191aa20af46d98db5079e15ca14cc2990a9e26422cfc87f0452023411b884e8533263c4c985a5049a102414c8465052e2634268859513210a6643f84090b4a09344c789930f862f045938baf0a92049c5fc853518020d6c059858b071a002c15184551b86170423c81190f6e264468884ab0532215c2af84d106ba0a843f289d70f421ffa14cc7c310fe170423c8879049a263c09387b71872368c6c9898d167a191c1358621022a33543ae8d510db6200c514859f1a320af42b08467053215c44fb4297849a09ac2cd843d0c4202f451a82971005169610f899312be21fc3e1898f12a202342a0825f0f3a116c51b824d1322165608c81270f6e0d741508171143a275227ccb2709f116060538a748a9f11d436245478b661b0a272c98d16761dac2c043879b660c3c1c3820384061e4225ec64b14e904564c784bb181e2fe459385a50bda1bb4209854f022a151a05fc169049a11d41fd809b017d0f9e0b18494817f05a41268127025a1edc2fb404189ca165425e8041017d01a61f380688cb7151c20942c993220a841fc81d306e611d4100880f06b2148c1c082c88b2b1654272419588ea0fec0938169049a21e40968195004a0dd449983950b6a1edc3ec4653814e29d2327c1ef0a99192e1fc84750eb621e41ba46478f862052322c92108bd0af669285fb1a5e180c15e44e5981a305c4c789270e32139229ac35b0a69185e117898883bb0c240ee434b932a1f0c43f834a870b132430b42d787060e1416b4197880a065a16bc51305ad05be343816e8c87215c419463d91ea2a022a8c73910ba15421a9cdc306a518d63cb8a84862b264c3e083148c67157c3d5462f8e4a1ce44d0462d8f86203454442898aea0a221f0c8fb0f1a0f82312c99304aa242c54b43478e461bd2160c2c106870d0c1a3899e8c3f23d447d840b0a4517e669285f88c2f185c112461d8316089211ac1bb04691866332860f08d6368a305cd970c1517e62fd8d2f0caa17e432f8331099225741128dbb0c2d0af632a83310cbe25742648dbb057a185e1a9845c8c1f1f8c330460b8fc636b2301cd351a9517ee699864a8bf334cc6a5400b8016187a264cded099111766f6845c8be737bc26445f19bde185a0c5cdef08b901ae0358990818b062c062455b8ab607a206ec0dd132916f62de89908b1f1594503436b8b1e264208bc72d022d04ae05d89b4819f033c068812a810f0dac04342cf927e2522082c0ff020900be167802e817f103405f43d782c60f5a079c0ff01e510360d7840c8bdf11944f04235846a28422f3c90d0c76239204fc295013d178e25586488b2710242c945df8ff6209a2e9c20b109d173e61280271845173601e835705420a2c29dc9ff12f509564b5853b04a9171e03185de897b12f42ca414b829634622cbcc0f0b2e263a253c69d14d10cfe2d7833e841f27ec25341b38f1a)) (q (ReplayFast.packedGroup 6 0xb7a062c465089e01c41bc806502e502f60ff82588157215c319405797f22cf406f8c01182e26345938057124e0b4c00282151466104a032c0bd00c902a64e6892a810f09341ee4021804226544c6899105421194204802d010d028640684a08053126c0144065817605bc41d405781be30045938c17124e0b4c2e7865a808707b43c7835d03da02e44de402180ae010c0128021132221fc4c7899312be1f0c12f81b30ad60a840938409049a1ad42ca8571072606fc0fd872b01721ecc2d5850e80af00940ae8021131e263402b8367098e264c3d0878d0f86102450c8561105a26441ac806480af010c010898f10fe00944c6804d024e1024126819f00ae1e844ff8991121a0a8423a81bf11160e4c4f280b903520be202bc98f132209342048127054211d435a81bf072607ec51d40438042009443f8057018a15ac0218367098e264c3cf82370452201a021c1610085015e4c7898d02c60fb453a899080871074162898f131a013424f80a9061226441fc898d04ee0a8423a80a10156010c11380bb017a0e42010c0210ad60094010805713261a9c51b4057824e26340268465002a05440ab815302b609c412681d500ae01640774157802a1194204836713261f0c4c8858505421f9409c86bd070207820a9c4650812049c4c68009049a1bfc016819f03aa015c08341518366264a062c2c514e10086012898d049a0f74012898d024e10240ae824d033e00b405d810702a22644150839302ae031401088a6818b0094093840902ba09344c6815113220a841c9804d018a00944c6802d024e10240ae824d033e02ec08381530302264a062c19d03261ac406280b903520be2083c24d024e119434389d50f6e01de083807682a702ec093840902ba09340cf802d02a60fb40a88107072a1edc03b4157898e219c51b899282a705d41ba837082a311d44c84107824a16d41cb405b933e105c3dd402986e603aa012c02500522654248849700b624ec0ab899108120a8450e80ff88121194150808790f228d2032c52f024e0a8423a8a01114e0e4a014c99313220094043855f00b6215c43487c30f421f9407f89910a9e021c012855f10d21e8442b899100b61f0c3f2862b08ea243443f84c11402041c315890d10fe13043e1855f10d21e742ba87a10542126c1f68065005225c2083c57302a103fe23a84bd0812153c0a880e7940215ca043c993010e153c4c8408781fe0094043859f088e29d44c8400b8166002a043c05b0b662c9c1ad8bf9016614d42c58c391426330407f864719aa250c0128151097630040738c0f182e249c3a0848b00160a0c21d86c31aa2368c6e18b3d131a364c4c88d111a32054c22385f91b66075c0438a33020d054e53a899081cf03fc01280e7088e29d44c84151843e1f0c486887f12be263c07389870c2210cc2248447116a24bc0e88465131e24344c88653054218ac547888b039a13040a788f90f421564391852302520e840c485650fc904361fc82c5053a0c0c1724107886213d207fc0ff07da009207fca75132103ce1848452810f34446c985f91b6a23441e880030c9219546c987810cde0cc43c3895d1b2e1994237838480b7016c2a7899080b7016c31988571325016e012805b132a126c4c6808701e6264a043c05b132a009424d898f010e264a079c78d108206cc2338201143215a42b2864101bb12fc2eb4087921a1e344208987040215a42b284bf142d01a631583e080b7016c4c84065931e12d453c405b80b6262431f86370762016c012898910fe254431b86410c7e2634034898f00ca111c043899280cb016c43f89890c561904486898f0c22258445a824d08ea10240324087931218dc31f842b130e14ac355861680d301a450c40659446070202dc02513d61ef41f683db049a049c23a8395053e0702017c0ff0d52112a014c55f07f20a8423a87c310ae1f943e489af0106016a012c02902d200a40438029004a26544c8837314e9009601787bd004a26440868028805f00944c7861112c2264401484bd005e1ccc06e888513261f0c36684b9062a1784032843281bb00944c7802f0e66157c25a8991005212f41fc82a1058a18444b084750f2618ac48682fb02520a3437282b901e613541d9884503d21d8c10d8531032a1f242148a1b0ce20542017c025131e264401484bd132600bc442837302a500be4c9898d004a263c4c88029097a1e4c09483f9058a18ac07982a112e224343e1884b0c22258443f887b130e24ac2e288cd020e03740f4820b005e236c15541538f8618444868987125617142e080dd03a2041a08cc1ad03d1041e2b4879f01da041c2678470805f18443bd890d116a0fe415084750f2618ac17d8a23023e20ec0f0823d005e09bc0f6821b13cd00964c88029097a1ef4014899102a6069c4c988570f860a841628a0906e6157c23a83ef146e1f943d987af14020b9402983050a0e016c041807d06ba0dd40928119004a0e4c1248251047a0f2c13683f4834f29d44c841a5835606940d3419583e2149410d835d0395054e014898d02a600240b1415380522634135824682a314940f881530b4501960a886290cf60192086c195131e05a448689a709ce0a1a07ac0f5021a07b20fbc533091d075e0fb83868383049c55240c386e615540e080c307f6049c2328169049a2a92083c62b121a) (ReplayFast.packedGroup 6 0x284c4c8898f13260d2c054807919aa250c0d48da3060210ec6888d510b66215c5e08baf0a9224343be81470efa26444c78993069602a40d48857121a05240918018828f364c08780190f421ffc0a388dc822719c42d785a6821f043c08986ed095a165c14b41238f420f640a387fe8033330461c8b2706b614d420a8a131322263c4c9834b0152007403c8cd512860c0421d81a908120a8400c802d04d62f045d78549121a25bc69281230e7e165c53f8071024e1a1c550892b0c260f5c116835f0bd5048e4c8840912de34442d98a45131e0d2c0d48da308c60a846a8855f13d2026c0628331064e09d469787871a7634f426280030692172c0918507049a086404481de82b3096410684d31a7634f41a781c90b2d0076054899310ae157c3b5898f06962ebc61c8b2706b614d420a8a13060226440ac81f708aa0a3459d8bc1181e263c59382bf003a0c74243800501060934143428d8156052e6888d511982108426981a91b460c940a5809b018a0cc41938d111aa201e40e88274850f049c2f740798abe01e40f782110b4e221443685ae83532a24316837f14060c842b782cb0ce206a2108c77d0c6a18dc0d041478c6e1fea054c99310ae157c1a5890d132221fc26887c30666087c3f28147005a21a440387a10422183431b81610d3e0e3c1af8409025216f44b782a1123e02a20a3c99310ae26442af87c30fca087c19984d112be21fc1a5890d03ee21a440387a10c6e058434f838f08121b44094850b123e111c02e8299028d0a061988d2f064e1e1c13ac28d053d07de4c685c903ed0896159866504ea089422e828110160a1a14fcd93031509e619887870317182c30c82790316089214ec6931289062e0c58281050e11ac6d1873a853309bc39686da852f1cfc14141f390ae157c3b2811703e506b63e188750c7608ec0d64283841e27a404d80c505050a4668889e8820f35440d98cc109ea34440a581070136031419883270519097e117823a83631b8c0f886050db9026e692825e80a310242328127013601443db81b103d90a0e32a833105050a36159866504f208940c584fd05010a0e4ae860f05060a0430e418189d20602068c35504c20a42017c99501a200ba143cdbd06a50a0e6dd85f0850336ec1a942799b8617ca13acdc3099109b636185fa84bf12342fd4259895617ea0e3c6c30c910096012898c81eb03d44c6410d821a071a12bca0f05ad095624a899481f3126c07c415b8ad6056a128c95f081d09262cf8994848318ec46b423d8c86263211bc6a10b1d06b643a856b04b6116c0768227035908d6016840902720782114c1c50ae1089e4988955125d0856016868903c1072e12689990f4e01f44014137826e072a109c9110b8907fe1508463081204e4016835e83e71a6c40341e9854210244ef89ac83af1e743cf87270ad620820e9c469054221e420489ad100604b20e2c8410871065e171834d04f60d140e2803b032d04260848405133d01c6190807083a313d408341cb9076021a0cfc5690c7e138c278825681f30df40cf40a594fe060a036c98f04d6120c4ed83b9140603a41de883b012601b407c836103da042c0528458838309ac36d843d140620ec165821283630a744d641ad8c7615e44df41ab86ba164a09dc29b0581038627b82d080c3263c1358423009a04ec043806102ba03842e382a7115503a601680e8832711d41508409005a280c093851f10f2064c165836f13be2aa20d4c6bd01d106062798180834f08d429a419f858a1d220cec60912d62304485886d0e9906562b0856b09b505d63998174832721d421a414f931e1c9c436863b029d06264ca88750b8501de09780768303172c185849c82eb257c34b86110a7a159c19586e1071504661d9811882e720ec0474159981e2c9c59d840d02b105be2068c1682c7105c0d841618c6e124a0adc5610abe1baa077c0ef1319053e486814e82b3305c29c41578a4210ba0a9c78d0c89047e43685e6820f19bc33540c59496180a03bc12102b1009e013873680cf093400485dc80832ebc2068bf9008101664c688570db1009645d88bd0c5e0b62010c0250042047c4ca806700b203144c940598812049c232875b003e09340ae81b7020e1edc38f865700ee01640f68885048a0a74485826907321f844c783cf0ee501de09384650f6e01dc4e740a981520e62062c12708ca06cc40a88530ad61e5c3e087c513220b2413c82a11216161a033c9930042047c4ca80670f2e2644232836d102a20342288a6f0f8209d41b683a5150e2532033c11f132a1194033802103de1e5c318854d12162644150849b13a6222a033c02112161e5c08f80c510b6157c1708153132a126c03341539116220c0f940c582a60084485879713220a844c7811f132a00944c681ef018a126c4e9888a82a700844858797023e26542328991054207bc4c982550ede25ac40a87c104ea16341208a870ad2126c0e982010c4a223c1ac83810596187a0a8c24d036e06fa08fc0210c8e264a07fc11f0bd103be2e5828081bf0aa416182fc80870b740f64035817a11b2010c025024e102401a89950042264415084750726264c23a8127049a10240ae819f0abe134443487c310ae1e8445387e5140100d60128021132210241508465024e0e4c126815d01fe1edc2da819f058e00d41ae8043086e))) (q (q (ReplayFast.packedGroup 6 0xc4c6805b00c6243402d8409003205744c689930696157c42b80030e2e263c1348991151e222c32c87a1124a29d402e867100da167430686bb076d018e204855f10ae0a8444288830ab201b40c7853b0125016e31e80038006344200ac15d04d20052019c86d121a183440488971255000e4c9834b131e018c00c815d04d2000c00ac925002a0192001cc39164e0d6c5d781af082a284c66089910066264c1a580a919aa250c2d98a45131e018c03480911b460c0421d8409003206ec6a88491092e21b40a48d2504da000c37e8331064e09d43c38d2f13d21cfc2cb805b132200644c9834b00c601a4436877d121a00b44c7873d02ba09a4492835f054202ec41d87850d0e0b2c00082ab02ca145c18d88970a51016e59e805a803b2434091400382ba000c125801c80d3264c1a58991054200cc22389cf00f2264a031c0691b2626444c78993069600cc4c682a108c6102403181a91b46330461c8b2706b62ebc0d784151426344400c81bb05de165c26984210abe215c180843b1aa216cc0fb80a919aa1cfc4f4809b0506031432a830f06620d3c13a87871a4a34ba034c99310da01a41088cd480d321b44c8898f13260d2c019898d0542118c20480630352368c6608c39164e0d6c5d781af082a284c688801903760bbc2cb84d308420c0421d8d510b661cfc4f4809b018a0cc41938275029234946978787003e000a031c55f10ae0d2c3e18449088e21a42ba87e50f421e744628a690a45016e191801f0305014e1aa83510fca13fc02d403f937606940f840338032263c13489b0803b0b8c1a680031062267c097816280330064034899100320a844c9834b08c618ac486801d00661e844ff8587150e063c16d4033803a264400c863d0066264c1a58885012500764c98991131e0d2c00c863d0066221444088831392007438b867100da08041b387a1109e082c2908157104600fc4c6826b0542118c20481ff046a0bec16f86b706ba0bc42e84033803a26344c880190c7a264c1a5862b121a239446e84c10f42033400e898d1322264c1a580190c56243446e879d0f4218f42608033131e014c2b089c90c1a02941db40538ce200744c88993003218ac48688dd11ca18f42608033131e014c1b38062819b14144c7826b012606440c3805d0489029613582a1005a25bc0ff8091125602942ac83990d0e023e04789cc814b06140c6870080c71e844c6826b05420d2c23187170c562434016896f0cb219440ff809102ae1674066884f01121834095892b0ce60e740278a7680a7264c1a58991003218f400e862b0fca26344c7890d101a19c44728717005a19642ce808902561a1c53a401d8032264c1a5899110ae157c00e888300a61e8431485de80a7220c03688850c7a024a00ec9930b6600cc61c8b2706b614d418084151426330421d8991003218f4150834b08c6263c6c9862b0bb224345e088e511ba073426086350f4233544a1801d11f2157c42b87170c56243433887e508e6149c316860d099624ac326867b119603345128316803b14141728053060a060410e85451a22354400e84970922018c6d182830e7e165c27c8071002a08d200ecc39164e0d6c20a8a1312860c0421d8a45038e195469286fd0662062c3c38d2f13d21cfc2cb801d09f1024e204868b031e1562031c98f09060ea448d85150776099403140339322006415089930696118c4c787170c56243443f83c912be1f0c46e88e5039a130442787a111f20ccc29085650d4208dc4c68219125e0254135893500660d9c33e88550742135c0d1870501ed00ce3f282e500a6280401984430a1100ce30f85bd088224141ae401d8322061c31040199326036c4c9899108120a8400c88831102272400e82290f7e2964036401993260d2c204899108c60a840528139131e00644c6826b121a1df400e896f0f7e1e8416182cb11ba20ec049863700661fec2db40db8f1a07142b2856901ba12fc31b85370f46156a036c67108e500764c8899301523354688899113260d2c4c78019131a01b46928cc118722c9c1ad8535082a284c4a180a51b2602446d185b3060210ec6a88b3d17822ebc2a48a45021e056400e86550e7e0a0c4f489f7018a34bc1a78278815310243cb8853042229bc4418881097e08bc4e4847309f619c417540a59322263c4c9834b003226340368091121a21b43be80a50f420f6429b86371146225c2ad892b0416184c1eb82ca814b264c4c7834b00322634436899100da024401684090542243403881270d0e2a84495861307ae0d7c25881e10556145a048ca8906fe0c84074406d93260d2c4c8846308120a844c78019131a243443f807903fe04e40528019131a26444c9834b00f207fc036802d12be21fc2318409054224343d0896f0122111c53a40918272263c135843d129e1a1c14982ab05f607b4456809106722702052c8dd0c8202942238a74814b00b420482a104d608ac0ad843d0d0a20bc10082cb08fa1204183886a80f3087c4868a6902c21a8403c406d931e0d2c4c6821f0f86257c4c8846308120a84115890d03820db41bf80e9077e125c105806d0cf2058403cc8c5109e036c45188e6803b2f0459385490a6a303c29c8597014a05ba00cc9930156264c1a5801d10ae157c4c88019110a220c436847303fe044a00cccc118722c9c1ad8535082a) (ReplayFast.packedGroup 6 0x13c13b850106ba007c2b581c5004221b4030898f000a013c13b800313261f0c280835d0ad6257c4c8802110da0d541a886710fca0bb43dd850f008e243420b8425056222b447e88fe80c3275c14d81ed0a8225ba019c03309fe0ac447182ff082e12da01dc04d0076042c084896e803f3494027800500ba01342d98b2706b6000c5fc80b301f6002c4c784bb181e2ebc0d786e905e60a8c0718cd513261f0c4c8802110da30e4043801f049a02ec49384671aa21da45148cc10e7e083c136804306620c9c03185c11a2211e44f481fb1a5e01a46d180610846037c1d7821480d3001400f8225024e1e1c0db827a80c702ec016824d009a263c13b8469089210fc1158447092e07ec09a81e105960a540af857313ae28f42028351007623f406a81f880bb191c4c9404f800626344c7804f132a157c4c8802110da264c42b856d0f8621a42e087e50f4211e420480e6809f000c010863d1322000c2348005131e1cf4093840910f205443ad825d0029010e0628290804711f424088310812049c1c480bd133e13fc0114033931e140403b88c30a2d008e20b8220800b000c010805d0ac601740028249132500164c88003131e017431d890d004221b4234863d011a150454183d912de147c03180051326008c02e80030042263c31d8991121a0f64234851f03d1008e44b80331256213c309820b047200b42b980a701fe0d7c03440058006263c02e8021061a2644234851f0c7624341ec886d0a8225bc046879d0f3e15ac4c6872d00d6008c00283030f3219c44c9831307d601642dd880d0f8a07c429f8149009e18e41d6804280d711a42b940638006263c02e8021061a2644234863d0a3e2a0c31d890d07b221b42a0896f011a1e743cf8063132601ac0d68079131e0bd424183ad026501e644b892b0c2600b405383d70fad01ae42a84a480c7000c4c784bb164e0d6c5fc80b301f6303c29a86e905e6330402e8021061a33544a1899108d218f428f8baf10da02343ce879f0ad6002c151843b0b662f044c68b3b03fa1dac39685570e7e083c4c980f100b206b4243840700c6041a02ec99300060084436805d00d626544af87c3029a228429b406b9322264c001890d004221b402e8543049a263c2348409024e0a8443c80a70eb627f455088dd0c8204b402881bf125602e430983d70029017600180210c7a1e84001898f09762c9c1ad8bf9016603ec60785350dd20bcc00582a31872249c22a85b3178200845d7824d0a92264c3c6879719823354210873f041e1024093899108ea1ad44bc896f0ae6080c0b880e71aa2017413d8671065203140e38d1106620cbc0358069132a0fac0c98b3d1b4604540e8822480d72f0459385490006263c25d835b17f202cc07d8c0f0a6a1ba4179800b054630e44938455131a2cec1f5811502962652034c2a10006049c12684090d822434010886d014e26b4550815f1256078430983d680bb3304001898f09762fe46078b270a6a1ba44938cd50e7e16cc4f48d108007000c39a80030c76000c03486990d3601ac20489930696000c2b5884f1322118c1508139121a147444781f506be0172034c069131d01b64c886bd06be2644150807913ad01a64c98003001215ac0e2834b00d610244868765131a00b44c882a103fe01b444181050c1a180409487a10ab2247c1cc896f00d101b603580030eca26344c9834b132207fc23182a1005a2434386899b04de00242b581c50812023c02e82fb0f42213c10585210a4608d410c806d05260d9c07a408f911e174c343406b80061cd403540798b7a0d72035c86d000601ac34c869b109e0232035c00313260d2c4c7806b094e2644048886d000615ac4c9870d121a023423f85e70efa1fec42788a5112e22842908a6106ca24ac04a885880d7000c1fe898c80770c2401d8a2e80d31a1c047892a80c706646d1405d84020714338833e809335440e28cc11a221cfc2d689e90dfa0a0200ac68705960d7c2764003802a000c024805c8007264c00188050b6228c400c40158006264c4028881110627241a58991002a21b4427888503fe036c100811280bb264c1a589910542000c308890d100a005420481ff00c6261c495822f002a2644001899306960a84204802d03fe118c09c890d100a237406d829d0f4204a44ef855907320de434381731399012600189930f861f6c10f869713220a84486834b100a25ac00a840901b60124167891b02520f0414e89cb0801012601681ff0542118c20481390c2224344c3892b023208bc40085e50f4204a44ef855907320de4343817313990066436896b0efa200429b855b0eda224c200401593220a844c9834b08c6102400a8139131a000c00c805d0092018e231836d12360e94228405d90ae157c190880d06be02ac261401985420d2c204898d10ae157c26887c30fca00644e8846302720db4035886906be1e8435e4049931a14f442b880512d6157c48680cf0e6607dc0578987097e1a5419581b0802b264c001898d10ae20142af8315002900964c6831510da14f442b896b0abe242c3cb876f0c6a03bc0ce898b099e20dc012874d027a0b5402487a880b703844c6401990fe263448687330b7605d200ac98d05a213dc35940039326263c00c815d000609a423389248007264c001863d00b60d2c00c8015131d016e4c889930696)) (q (ReplayFast.packedGroup 6 0x21fc34e8765005a2632000c0010f421e3414589908003264c00a80451322173402089910b9a012400080191319010602080428093126c387851b131a15ec43440199322173400c8992808b0d2c4c9402d82d20b1401e825301620d5c2e6859301021d3c04c835c80331e3442b877f0f1a1f0c30a82890755005600c80150aee264c42b811703e60aec2394015931a26441ab8019132a18ec48680490a3205fc02580150c7a21b42b183d90a8215fc01e8253008a013a00ac98d13222654024851904d60d5c1508463002a012c00c80750b9a264200ac783007a00b420482cb002a0b9c34382fb00fd013e50087ac80972634024870f1329012600c8735131d006602480191322263c4c989950096263442b86330b99011643683571006027c48a4019808a01244c98805146216c400c404d80f60ab406c80d2808b264402285cd0156264a025c0010b9901164c8899508c60a841ab898d016201143c18253007a1024040802d03fe0cdc2d382cb0d0e03cc26f4045932a26444c685cd0f1a02c423182a106ae094c01e8409027217340ff808104fa0cdc17d82cb035500e61b481ed00720c240224049932a05a412b8993132a0b144c8822b02d200f41ab849b008220bc22684ff0b25011e2bd87e91319010e4c7821312c61a5c3c687c30e36054c0e285890ffe160c29b892f109a23b42be86df0e4617d425186630cba1752000c253016209ac28c82450c46190400085d7110600fa020c61b131a02c424d851a807f27240e2403b932a11a450640239326000c01d834b0e6a264401184191319008e4c980230c3500ee4c8898f13260d2c001849b00462634019c00302d2019c00e40238006264c1a5849b004603942af890d005609bc13580590b760a841b9825113fa274c01f402b849a05a427784e08047264c2af88570696257c01189930006056c01984d10f1a00aa019c99310ae000c2318373054229ac02582c500da19c441683eb014100961378a428047264c0b0893f0f8619dc09886a1100d007e3ef898e803b09340b4862080171dec11f4007932a05dc4b0886f11ea18ac4868861042e219c3e88188800b21b40eb88648007000c0108005000e1e840058995132628dc35586a90031002e00180210c7a000c00387a1004221b40468003132211a400382c303960b1c01180330b662c9c1ad8bf901662ebc0d7858b0456093468889930f4230e41b18a13001609c40ae8025032a021c4d8803b1b460804233883b0ce2330408d89f5087606dc0da81b90d6209ec1a1829b067a112440b81ef008e349466a8c0d041a015c024400b9872264c00580031322001c1638023164e2ebc0d7835b17f202cc1b184690586072c06b8cd5178215244c98005042624342c58a13006616cc115824d1a221e84010886d0efa14dc13f83d9003a23c44758cc10c8218dc42b89430076006459e8a45032e082c2b285e30596046c0ea808907ee349400f8da3029201240c18040807709cc24b8a5d0012291a019c007131a264c42b80030f42008443687ff0f8a1f044004007800a000c0108007132a264c51b88670d561aa400c4007800626442348007000a008431e81cb063e0a541bc8402800f000c010863d000d00961bf8136800f264c0028003004200944c88003000a18444868993004221b401980031322001c0168023004221b421a81e8806724ac053812708122a82012c995146e1aac35488670031008e234850d1072240200fc003049a0dfc0e980830e3d002e001802110da0842003c007000618f40104007931a00144c98007132a157c51b886710d1001e0038da3000626441bf84690016000c126832110060142005c50d03a5001e00380030c7a0082003c993004a264c4c68d111aa226440018b27175e0bbc1ad8bf901662cec3b581a70b16002c61c8a13055e010422a80ab198210840038993131a000c2af80050aa2008443683eb0f8621a4433879d044e007a003c02319aa1cfc6928006804b000c01080050aa626342af872900b20ddc29e8209152615444b5886d0c76047c0678263054a100411d88f1099a28fa011c005000600845378024803f210c4c688570a7a24b4244875707ee097a002c003004218f400240078b66291412c804313d20cc4697832f04ea0a84204878713be09ea002c993131e001402782771322000c010886d000e2654234803b009a008c001801f004221b43d0808c8047008c03b81210a06140448680c9017a098424080328047000c4c78007132a2644234851f06ba264c00f81b3000a0084029847d09020a84093840913ae02f44ef835506a207b4011899f078627f2029c003131e00144c88993000e007c0d9899508d2147c1ae804f00a601c401680470f09014e4ca848506420a8439e8409143a0952023c445026a0d7a01dc01f0006264c010886d0f2e040c2d481a0803f000c4c78007132a2644002804f010e01940538127063e0b0c0af8150800f264c00f82490006008400f825b0ad6013c002805d009a263c4c987c312be09dc4c8886d08d2071407680070006007c010886d0f420232003c04708fa120421f80d10076001c090890d017a00ca003c003131e2644234851f06ba07b408e898f090211f4241899313220014001802110da1f9402988550a1e001c486805e808f0174001898f13262644234851f000a) (q (ReplayFast.packedGroup 6 0xe9a00dc001003500960008036800f0004003401f800200ba00bc00100c9004e000805c802300040a6400f8002018a006c0010079002e0008024800b00044c9804b00022644002898f1326002433880528013000c162847507f201e2002c0010042264c42b855f00c60e9c0c48049007a010c4034001800226342af8991000a005c0048001131a00144c8899310ae0134005853d00b60c54308896b103a015c2b3824f00e5002e0078991000a0d5c01c804d131e002c1278004801704340ec4009810a11a401c849b049e01c4036800904de00e424d89930002263442b806b0a7a08f4308896b03ca17f40aa802706ee0e8c3b38511056d00264c78047001a02dc005400580720dcc0028991001200444c980cb000226344c98857007201ac43681490222010452b80588023126c01c40098072126c0304005800226344c9807d0072263c399823d0c2225ac07c806b06ee109a000c001005200e2000c00100120044486803907fe1064126807502d2263c30880050386013a000c0390936264c035899100022a7c03a801e8003126c0bc817b07de0002004c03909360904008806b10da264c009814900120d7410d802b02ca25ac1e9402b805600b2004c01100d621b44c98013029200e424d803b008a1d9c524876d006207c401989910072086c1f4806b10da243430880390822106c24d800f00d6106454e822b0012099c03381ec806700cc4c740458072126c4c9801100d621b44d18033131d00ee0088039093601ac43682c51326231c15889a30066263a015c49b00ea01440154031807201ac0cf841900ea16840a7401381f200e2008c039006201344c8801706ae004a007c00f093600e2007c00f00f6263420c8038801f003c4c9885700f609340358011101a0adc4c88039110a00ec270801d02d20114486826f00be05944d5819b00b100464c98857049a00e40b4805f0bb5003e4c9807b049a01ac0fa800f0022059c17482430c42017c001826f10820f14436890d153e294430687fb136d011e026824f03b200e402281e30fde01b40bc8383008d01f64c6885703ed01ee0d9899280eb126c135802a80e7081c0ec406b93220084026808500d616e401c846500e901ae1278020809f18ec3938674802726440ed835f0026078201cc003132200544b64037946e264a00dc01b0492264a00dc991132628dc4c98063003600e41ef884f131e080433888470b8211e40d9804e802701cc056807d08d2004c01b406980d615ca00bc011002e01a203cc06b01cd013e00a804e805b00b40104005800a008203bc015017d000600081008077000401d4071907a005600a802280d7005401140658c8e2652030c00101c901761f9899480a70fac4ca404b89a22652024c5751329011e000816c808b00040e740438d52265201ec6ab132900e63578994804b21bc4ca401b8d5a2652000c04d0002000c4b6899080330d9c41640018002126c1b980ea8027019419d40019326006c0108001008e009424d801b0042093c11f817b06e60fe44c880190285000600d802508ca008400080c3049e0dcc009898f0096126c1fc8045007a248c02183c700c2012407c82c5050a184448689e70cea086c34180388093126c00d80210026263c01e8043078e1f0c4c6853d10ae157c2df85911059010e058857b131a219c434403d8f86006c0108013131e012c01e80b10af62634399853d079a215c0a2403d8036009401080010186126c3158013131e0f1c07c813e804b006c0108013131e005442580c28037004c4c7849b02d20934012801b007900964c9804310fe017407c802b003a2434012401b8026263c425849b02ee264c00e87c30026264c4c7898d0e66215c29e8315037a016c3fe401380262634135849b0055004e009849b0066126c02480090036091a024c0131326215c2af81f70f8603e4010886f12be12e424d8169048609bc2dd8059121a181c3f5401386e62644009801100d5004e24d824f009a076402480710936004c0bc805280e301c4006817b00a501c623481e106be08140f5845680a7014c0054049849e013405b80b5132211a4042804900d7005c03440538936002400d8340809b0054011403d849e05a404b401b803609ac138899108d2088c1198043002a0d5c0358357007a01341664043931e1a9c025802101f2053a00dc99108d2088c118826f131a15dc00d898d00e2264a00dc9930046014c2b687c30fca010c041801b0c6201da00dc2c51332006a03bc9930f86014c2bb87b30631010e4c8895f103626342bb87c30fca0b14234807703f6263c353804280ef26342b6894a80eb26441ab82c506e60fe4150894d03ba031c19a407184de1f0c2bb8857105a18ec3d985990e0501b62a587ef02f2144a035c8db051d010e4c7898d02fa0ed2005c24f001501062b580210082010a034c99106be03f2033c681083e0ac4461813a808f02c4023406581820daa031c7c3132901860b58627047d016602c8a2680bf15ec2bb823e80bb15ec2b5823e80af26344c7853d0a5a11da029c857132501160228125072d0146385898e809f0b141ff80e68097258c4c940498f9e0782022c09d014500860118020808700b44c9898d0e5a0162020c993131a15740f3402d94f6264a00cc55901160d7a00ac9910002005400c84eb0b990066000890d002a) (ReplayFast.packedGroup 3 0x4c88001002a021412789788003006c0118003058a001c4c9800f000a2634010800b0002005c00884791322002448680211326003c0008011004a001c005801f0c2200344c38427045e224410b4009931e00244868993001e008447983d5002600fa004c89900121f54213835106aa19c4158876d0c1a2724126801d004e049c00c849907ca015401a401b8ad6006a003c00300422644014800700ed00a60108993002e00a44c78005131a000c0378991001e00040088479004d00a64c98025001e00840e283d502821b52013c003058a0ffc03440018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880081000000000800020000000000000200440a0000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880081000000000800020000000000000200440a0000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880081000000000800020000000000000200440a0000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 90, 101, 157, 175, 212, 219, 231, 235, 250] 0x4000880081000000000800020000000000000200440a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
