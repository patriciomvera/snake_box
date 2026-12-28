import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1141d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe65c5250)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb4561234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5a034)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc157b2f4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5582f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdd5b3364)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca31452865)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc8589310)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c147) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xce19431843) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x105163) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba35469855)) (.fork (leaf 0x10716f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de39c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0x11218d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba56d236)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf25dd256)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a224447889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x6a054)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x19222424809)) (.fork (leaf 0x1101a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe3dc037e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x110a1f)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf15db256)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc05792f0)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1181ed)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac678cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1101f7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202384688a1)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1288a0)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe65c5388)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x15a2744680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1111a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12681c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235462855)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe95cb252)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdcdb224a)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa34c62855)) (.fork (leaf 0x108a0f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234467851)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c63867)) (.fork (leaf 0x11518d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128820)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12c828)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235469855)) (.fork (leaf 0x10616f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe75c7250)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c63867)) (.fork (leaf 0x10f18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x72064)) (.fork (leaf 0x1171a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xea5cd252)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023f4768dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x129822)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109147) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023c4768b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x123816)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x112a23)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1d3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfee41c82308313062450741a7834e06dc11a43f584621f5447843f38b2a2a942c943e18fb628621d7c3ad14e60eba1ecc3e114ee0f8a1e9c247094501c6038853514290f464e88732879708f437285fd0bed0f1611e85fd0cb217da1dec325064208ca0c1c183141d0ee640a8ac910310e8e4d589af05d90e863fa895510210e761b7846e871321fc4418234870f285442c81e110b90dae23d870485870b1c161822a86d33ab475e4289851233d21b3c28919e50d761448cf0868f0a24677433f851233b2128c251180d0cf61288c0486730944601433584a23002194c25117fd09be1378bf8862309bc5fb430f84de2fd2183c26f17e50c161378bf084e709cc5ed42e984e62f62173c27317ad0b961398bd485c709cc5e942e180162f2a16fc27b16f10b7613d8b7685b709ec5ba42d984f62dca16bc11f16ad09d613a8b4685ab09d45a2427784ee2ce213ec277166d097e594827d04be2c6a157c27d162d09b6504826c808b2824022425984b21f0450b42ab935614c438742a58fb223c2150c2cf04550a562ef85e1144901d603a822a8527342c3ed8d0c851333a40008cea850b2f743058bde82ff05fc5074283941a1a2c549868885032d3c5a882798a662842139cbcf047a2f42137cbed17de043e507810f0c622862131cbdd14ae2f7a12ecc091816096e0a08a0e84a32fec1208bfc82432ef45dd8a51172502fe05f8ba68017002c5db8ba7049a002c132827b176e04845b48b791716002c13d811f176e04845dc8b9f17422e4c5c38b7705022d9a126cb7d149e2dfa090cba716be291c5b0400b8506048413d8b7b04ca2db413c8b5d04ea2d3412d825104ba098c137824d00163aec75c8adc8017002c575424d849a2be2137c26f1605098e1318b1084bb0974590425184a22cc212dc273167d048613d8265023e09d413b8b8f17222dfc5bc8b6916d62d845ac8b4716720a1412f825b16322c6c58a8b0902422c1a142cb290b5a2c92141c27b04ca047c5d18ba5172609fc5c58b7916d60a065ab8b4f14862d4213fcb9316fa29345bf427d84fa2c1411b8b0684fb096c584427b96de08fc5b84265823e09e45ad411f84f609f4132825f04b62cac5968b2516322c6c58a8b09023e2c1a13ec277167509ee13a8b4884f309e413b8273167909e613a8b4a84ef2ccc0018b3484eb2d0411d8b4284e709441328b2e84a309741288b1e84bb098c12e8b0e84c709bc1318b0084df09bc1398eb91d6e2b6a139c00b15d109be1268af684cb094412f8b1c84a309741288b0c84bb098c12e8afe84c7098c1328eb71d6a2b62132c00b15cd098e1268af484bf094412d8b0a84a309741288afc84bb097412f8eb51d662b5a12fc00b15c909761268af284b7094457d825b04ba3ac47578ad284bb002c570425b849a2bba128c25104b63acc7588ad484b7002c571425195e209365048aec8017281456f400980122a44005424980122a3c005424780122a34005424580122a2c005424380122a0c0054007801229bc0054005800a28d40034241800a28cc003423f800a28c40034003800a28bc0034001800228b4001423d800228ac001423b800228a400142378002289c00142359416281c51042339412281450f4231940e282c50e422b940a282450d422993ee002a111c9e70015087e4b8800a841b25b400541fd92d6002a0fcc7ef000d07b63f6800683d31fac00341e58fd2001a0f0c7e7000d077e3f2800683bb1f8c00341d98fc2001a0ebc7df000d07563ee800683a71ed400141d18f66000a0e7c7b10005073632580068397192400341bf8c8a001a0dbc643000d06d631f8006836718f400341af8c72001a0d6c5f1000506ae2f78002834f156c00341a58aae001a0bec551000d05ee2a7800682ef153400341758a3a000a0b9c519000505c628b800282df1444003416b8a1e001a0aac50d000d05462858006829f1424003414d8a0e001a0a5c505000d051e281800682871404003413b89fe001a09bc4d9000504d626b8002825b1354001412589a6000a091c4cf000504862668002823f132c001411d800e1324002411b800e131c0024119800e13140024117800e130c0024115800e13040024113800e12fc0024111800612f4000410d800612e40004103800612dc00040fb800612d400040e9800612cc00040e7895e0022072c4a90011038e24f800881c3127400440df8936002206ec4590011036e22a800881b3114400440d7889e0022066c2810009032e13f8004819309f400240c784f60012054c2770009029613a8004813309cc00240978492000204ac2470001024e12280088123090c004408f84820022046c23d0011022e09280048113048c0024087823e001203fc0e9000101d6073800080e70394000406d81c60002031c0e10001018606e800080bf036c000405d81ae000202dc09700090166049800480af02440024055811e0012029c08b000901460448004809f018c000404d80be0002025c05d0001011e02d80008083015c002402d80a20012015c04f000900a60258004804f00b4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2420c45e58476110a224c0090891016e18c8a770635014e029805b062d178e18e8a45062d17862cb8a9d0b39177e1028a6304111706508870d153e1c2a093c24107de04040c580f5024d1586297823f0eb222642b043af875e285a04dc23f01350f6e1ed8a188b7f1c2450845bd8e0e28422ddc70d14210bb61768a148b7300043db45b791aa285a2dac8fb1431091e12389e88b6723c450c45b191f22862255c249095516be11f85608b5b216c50a45ab848622fa1d4c3a9142d16a611e80ea85d70bac50a42ef85de2852178c2f114290bd617a8a1485e70bcc50a45a7847601920c2c185141d16961d88a16874f0e9c50b43ad875a285a1d5c3ab142d168e1ee8a1887c70f8c50c45a18482049a22ec24508b906060c08a0e82c30584506415b82b628320abc157141905760ae8a0c82bf057c506459f847a17da2c9c8d9142d16463448a0c8b1f1a14506457d8d16283228fc687141912c646d8a1685cf09244fc42db8e0a284213bc23b0a3d093600484b081430b9c0508bc5177617645de40a18afa0b6c5d3824d05b62e9c2be80a104ee2e645c082d90a1e0a0416a827d0a660abc5898a39162909365c98b97049a09da050cb7d01422dfa2c5ca110a6226ac305870482b3056450640af939e1bb426340ad815e02b411545878ef214c42cc4585941e03fc0c581888b070ae41de82f686f30de411545338a662c9a16dc2db175d10de21b8e808b0310dc73f457d85b62ec2140c28116a5143e2878b628af728443a28708841b254449c820d102d15de49f8945081d15d649e8941081d15b672e89591cbd0aa66ad82a91ab9158e64987491929157e50887430c061c322aecdad110a36ba2adcccf0f3e33322accca1192632545354557912628922aac25505d9154e12a8a148aa3250c277454f942a0ef42a6ca1505720d2417a454b85920d122a4c0b1041d061e0c38a0e8a8726944d08a248a6f0ae41a244db942e26ac4d78a1504aa0ea2261ca7906890f7e50b825508f20ea21e8c54507a10b8632c865d04610b7610a820485af071c0e2822a84ff199c334823084f70f7c50c42738876130a137c23709b50996508870d155a1c22131c6010e09094603f80970455047e31187430e6d02fe191831f1445002e131853704a209bc13a8beb04e60b7416b800b023e099413d8bcb17762f345be827f017e2dfc5de857516a102fe5ab8b6b017e2dfc5de859f16c102fe5bc8b6716ee2e345cf80bf17650b5e16b8b8705c204845cd42dd85c2048416e8b9f176a002c5e6453784ba3052131cc29184e14dc60b8263183114de13a8be706220cf4174c25d182509d6174853705b62ed413a82dd174114de5e482db175e2e9c5e38bbd14a62eea16dc275173a2e6c13f827784be2e0a13ac25f05ae2e2212fc2db0a6e150c13a82770a66097a2a1c28116a914de2878b648a672c8c27e8b248a47336c0038cdc8a4334640028d1a8a3b0a44693451b9bce22cc6f445198a36146450b8e53128e395228dca0d1ca610c472a45199ca610b472a4437886e39f42608e7a886f10dc50b45179d3a092474f42df9d4a002475342dd85ae2e3416f850f04ca2da216bc2dd0a2e0a0416b45178a1e2d9a149cd0d052628641358d0a8a2b28444d486090e09144e080818b030d1446507818f007a060a287cb5f0a8e2d82286cbbb177a17b42f382348a1735546b48d6b1ab635746a78a7d1a8d142611a8507847e08ca282c9a90db6265a281c82914491406408881b09e2139c11a8821144913fe40d881503ba13ee278823489cf207c27344f993d6251449944f592a224fc49a44f39422182450889a90f0e1c2a277c937159a24ca276c52b0e1d13ae3858a1089d3182438544059c72101471d44e7904a08d2272c9431269137e50b81ed03be235226cc56509be136a26bc8370a4e147a26ac4bf09a7158c2b2823089a328444d58706899f38e41fb8e3a835f28440d981af0e0d133650b88d7158a2362265c7031421132615b82ad04650fce6d68daf08da226c50a42298f1208a41f944c793222b3c4cb42a185960a82262c9cd132102a618980a90631130e13483da898326ec50844bf8b8e05ec25ec5d3046912ee3f887f3046112e61f683ef0465029e05180a7045505ee2e3817b0b850dd623c837508dd12de4698a16896b17a42f58a248967241448088ff120608d42f185e5144912be71c89071c7512b644b889d046912a650b83ef01ea0eb2253ca1904c20fb41f2c3e514b60f7a21bce7b1cfa10dc4d68a14894b3a0c2498e84894724244878a2489430fec4c8449f988a316a24ec5d50bae114a24dca970b9912664308a14881f270c2074497880e288a24aca0f0312296c0c1448f91ea2b2447c44879cce0914734448594d2081223dc225080511b66d683271b5d11a671c8e3b122a245c11a445b9afe365222ccdf5048637da22bce8708ad107620e8e9088af107474744418882285222ac90111fe2892229c9c7137e2892228c8f71431113e50783cf078e0612226ca19139e188c478444b8a4a2842224c9ef138e1e644fe44478cb627c449b44458aee160c2e444438ac6147a220c2f114e60bca21fce3907e238ea21bce7b090239f2211c88d1449107674582471d190fee41d83fa883327b44fe44118b862a942e2440f93962892206c6f10dde08c2201c1bd0405) (ReplayFast.packedGroup 6 0x255440d46f79cba10f472f46f58cda14cc20e862705d2115c19e46f387d2288a377c14b02d61712369c74504691b463a285ae8d7f1afc50c46cf845e288a365ca7b06891b1e6388c868d8b13c42e146c38e8a1ce2360c60305b51afe1f4843307c51af63a2853d0e7109de29282768d7702ac1a683448d7312dc0df84b08413080c53082088d6f1d0c39d46b5839a06d439d4481937a120450a41a585b6069427542599056209c512425784b2095c50a46b3905208d2358c951127a24e2357c1550b1d1ab6244849313211aae311873a8d5306f40cd469588f21a52353ca0d02b629540b04253942a094c19082f48d4b1eec3e485b8891f123c50c46a386e60dc411541e58b26079425b46a18c0e16f234fc7770d3b196c3b9469b8a721d14260c73d15661ce20cdc0ab098106560ca819b07791a66481890504691a5e4d489928d2b12044c943798cb6250c49d437786ee0de2349ca19139d1a4607a815e8387070c0e0822a8d1f062c0c783bc820b04142d4468d870a0e0c115415782ae297c0ac468b8316063c119468986fa1a1e23c846e8aab285424089a9142e285416183490aa9130611282150256083a1f2c3e5143112062608481142d1a165068035031e05722a8c65b0aa11a0e4d389928cfb15bc13b467b8db6284233cc7d30b7119de0e885b28ceb36ec6de846d1b4219ce6c18d8c8ce3385c717466f9c2e38aa1a3ce091bba0d1a317cdb31b8d18866c48da28c3f36246ce461d9ac235da30ccd371a95147669b8d5085ab0b5428e45238a46147230bcc991959185664c8cb28c27145c641461198da320a307cc6d19110ca61948c5a84bb097461b460d983a30da2ffc25d186117e660e8c308a37146c2fc86211c15146e28d8e188bf317e41a3861f1bbd17e62fb861d1b9117de2fa86191b6917d62f986171b3d17ce2f986151b1517ce19f86131af10cfe18386111ac50c1e149860f1a990a4e14982d5060e0cfc67f4293852634e216ac54105aa183466245418a8217fc65745418a3217e464d45198a2e17dc64245178a2e17d46374517865217cc62e4329860a0ca4623430584ba0c14619425d85c6097460f40658476028c03581bb00c9142615b8823105a0ab428444439076149411d86e70a82110a243c9690f8d08e64f987c4809308e4024425f84be18ba140c25f17560a0428c8bc285c7097c1718517175910de24384368c4b189421b462b890e18aa336c6250c5519ae71b8e468ccb38d472346639c6e3912330ce351c89197e7088e248cbb384471146579ba60d9a32acdab1b81194e6d48dc08ca336ac6df464f9b5236fa326cd7f1b2d192e6c08d948c93355c6b646479ab235b2322cd571add190e6ac8d6e8c830ce46a1455b8ab6350a31fc55b1a890a2665c82888c7b32ec144463b9922329231ccc8f194918de6488ca68c6b318c63c463398ca31ea005c00b18a518c60058c508c5f2eac171425f8c5e097c5c2462f97022e6216fce9505bd0cf674982de86233a5474c42e99d263a62050c0a118750abe0508c38801702840058c3c84eb0abc61040a18c5e0ba419e8311014209d45f4462f855e3092316c2af18450b7e74b82de883b3a2420e44379cf210da315ce77086d160673a85808c4f39cc2c044879ca2121a312ce4f090d14ce72685328a1f392c287451b8c42381a1b3cde506cd0d766f1835c88b3378422c851b1bdd116622c8dfc8c43187c3108ddb0a3637aa310c4591bf1187e6e2861d9b6218666cd86179b0e18566ba86139abe18466a4860f852634d219ccd070671156e6848338866b341419a45219a060cd2187cd01061d147667e830685270cfc28e852119f60a4c68745218a42347228ec51d1a510a26665828885cb332417242d9998e0b62291ccc305a90cfe306833f0a4633042ad8cd08a47148c66f460d995617fe64b85f9990217de63585f598b217ce6218329985e0c1612e8c1a85c72f04140425d8a320974194830517c22efc171425d84ba303228ccba90a2f2e045ca427d962a09f21b4cb1304f90b7e1b482df0a2e3a8a16fc2df1d550da61b485190a2e3a8228cc2df1d51121e2438e650a32396a243c4871cdd14ce2998e630a323962299c4871cd9143e2878e610a32395a287c4871cd50d9e1b3851b1be50d9e22c8e0086bb0d7428d8df086bb11646ff4347868e146c6f6434788b237ea19cc339068e0a4c68b43478a42349219cc51d1a610cd619a83390526345219cc5211a450cd628e8d2e861f0c3c19a82931a250cd62908d20861f14746964307860e0c3c1498d10861f148468f43078a3a34aa144c289060e156c66c43078a46339a172c36705ca156c66b42e58a46339216cc35d05b2156c66a42d98a46338a16ac34705aa156c66942d58a463382157c2af067202845f2830e855f0974608428185020cd418382e517c50a0612e8c0e84fb0b64287828105aa09f415785328be3183450845578c021b942cf43539bb20d4c6eb45038e821d143a387430a021f3c11a84f1102a139c28144d985c212ec11884f709b10fce6d68daf07e6155a2f7c2d106ca130a2a9c3490a6d0ec64d48a17135e26ac2a983b08bdb22cc1a240eb847a0dcc07880ea89b726a426d44d78476135a2f4c23709b112d611d808300c912ce47f8901096a12ca2f3c23b00d60afc0324419847a04e408380ea8013))) (q (q (ReplayFast.packedGroup 6 0x158c63e8c6718ae22cc4e78a19092624d40a0820704421f1c14287b518c231d46458ca1196a0b942908d3f185a0abc00586330c720a243208d471aa6190c3d58ba716fa04843168c350dee27446cc89c31c92375c7018d7303aa0a6c01b8d5b182e35a42fc8d7d1896193462f8c71190e327465882d9061e34ec6a78d651af61c3470a860904921f443eb821f09f6270c4e584e70a02103c0eb86b289f7237440a87bf09f50a7650a8d850f4a11b422d829d0c9e312432b8c5f18e2321c64e8cb105b20c3c69d8d4f0a1635f46c88da51b76373c1ae8e0f0cbe1d547108e0d08b209246e58db71b4236346bd8d651ab63574416882304b208d43c0852b0af5024e21387c08123284405e87850b16034c0678091012608cc25c81010b411ec6699870b197a32a4508856318fa319c62b89cf1432124c21e8281050a1ed46308c751916328465a82e50a4234fc61682af001618cc31c82890c82354c32186f7044207e63eb89cf1432124c25289d11b3228446eb8e031ae614c427f87490e361ec4256823503f2200c20841f99aba35a46be864d0c9e195c0fc87dd0842109c3ed8a228fbb095450c8a110f821bcc3c2858b0a2a0eb20fccd831b2236946dd8dcf06ba383c32f87551c3e385430487bf11ba07e42d647db817e1bcc23e83d28503283401b87590256088414047d794221d1429784fe8fa328443c087410b8107564e78a1909262844459853109fe1d143a4871b0f6208d40ea8421084e1bcc511879107ca206c17d81e903be0f4c23e85ac83ab1f4440d879103b207543e085ac8fa307a40ef88230b5a1f3612a82a28f8f283401b86a702da0a023e2c6f30442034c10380bd0ebb04e43ae47c188fe12aa3ddc3e507c60bec031875d08811ec627884108f5f09ac37983e48f5b3634357cda11b6d13fe50885bd155216fa140ca0d14321a9c0b383e30de610a40ac839b0955097e29f87328243097c0908280853b286461f8c4102ce05b40d084b907c5092650c824913d61bcc4c9873505ad088e05583510d960d144598a17053a13fc10d82150ea2284450689a9128613cc0d281e50b26088c0e68235029e096c5078203045a1d04278828d043e24b44cd871b0b8a1c2435744ff853a02ac2ef8a0e843f24e427f89ed13d6139c10f8a248d8b26a4508429d942e02ac1a8834511661b2c1b28707142226a44ca8993053a086c10a87370ea228343d08943125a07942c984eb034a1eea14ec707142e02ac1a88a11135226544e78a190926264c1a286cb11660a744918943141a00dc21886c5142e28444d487ac8d8b283c5068a19142e1d64095815902b617c40c5818f02ce05b41ed826104d608cc40d8811047e052c26f8234853b1c1c50b8351142226a44ca829d142e28444d487ac853b283c055828f0516273c50c8493142e28444d4834506c60d7c1b288b30d960a744e78a190926285c50889a90d8a17c43048601141a1d640958037044205840ac819102ce05b421783db07c6288c13083fd0d1612c411f87bf0f7a08d427884d48d8b284450b89a903ca1b1214ec7af0be218245068759025600dc110816102b2062c0c8818f02ce05b414e842f0a9e0f8c06f8a228f5f285450c8493142222cc0f28593096e095c3e087b10f5e10f43e287450f751f162de807105e60bec1de840107c91f0650a8a0d0eb204ac01b82210f82063c0b687ae8f8305840ad805f085e109411580bf008e0bca3ddc71b046a1bbc27f46c5942214c426882db0e8a1c6c11a857f0d891ede037868a8f6b30b41578a0f189a313c0c98c35182e09d23d8ca11000608d43c281a48f5f285450c87b108020ffc1de87ae8f63285450c83e507c6098417d81010f5f08cc03782f28ea308543a88a108f570da401c827c8b1b1ed41a887370482283c4e78a19092628443a1858d094e1eac3d887a5141a04ac3d747b58e0e26522c6ca11142e181c275858d0b791ece69d8d4e8d9330fc3648c408e1b28642528d931b4a1c323d8ca0d02561e8a3d7ca0d0856284450680370a62056407b84d08f5b28443a18a170c0e13ac2c685bc8f5728443a186030f0a13aa3d4c60305571e1415547a79c72248471d47a5942a01bc1928440832730fc0c98c40866336b41988dae8f472834119868b00621a9a3d0ca0d142e250c5068a11142e13cc304874503ca053c11a479b9c3638b23ccc2e906791e5e249848913291e4e6348c708f23273c50c86f304d6124c1f24771845a081a3a6cc930e9a3252256cdad095a36ba3b7c92313251c3632a86750cae1c32004c95b00111db613383da8ecf10f4507470d8cba373c3aa870d1c3d1d8e0dc81bb04551d7e26d89ab0902017c176875d808e08aa3acc2150256081a39bca110e861cda3aaca191c5210fc3308e311c821bd2379c3eb0de50f4610c8213144506ce4e8854507a206cc39c47058caa19d432b8dcf0cba0d7438247538a8e0c4a390c7410e411cd639a8a188d571d0c35547518c1228323a7c215141a086c2748a108e6f284410d821509d6180c506473584ce0f92397c1bf09d50936117843904991cae11a83890e471f3443d47218e8e289238acda51b75019e03385a68e1b0d74707470b99ee095c67c4709829a04ec2e24707851e0a2c16b40d981b2288a0a7c51f029e15f2382c6611c1e1bd4381ce1f0df738c472046f98fb2) (ReplayFast.packedGroup 6 0x22411940dd9af6364c6d28704816f273c3554071891611ba031c1cd0e75001e0558351068a1b2c11180070436085410c8213141a018c05b8a0f06c60d7c50888b3015608941018139027e009c12d80dd12aa13e449889ed051608ac25a807100d628544d585bf0a0503765088a190922042c379827b0e6a0c2411585e70b4e076c50a853514d6037205bca0f000e28441098219044602ac1a8834506be0d8c05b895514321bcc04980ef090226ac17a8255142903be00380ab06a20d1405b822312aa286421e835f06c6084c10c86f300c61e5c39a83e307ca041c184828f045602ec2d340dd935616fa05bc0ab06a20d141b180071422084c10c822301de12044d58a1504aa0e8c17a80b7017e10841d880dd054503be003821b197e32a4508856318fa319c62b8215141a0a1460b827501421eac0558b7d06a20d141b28ba7024218346278c6118ea322c6508cb505ca002c31a863905121b2c11180630e16148431f828d1c920a2c147836306be351c4598dc31a6634fc6a9864301de273c4cd800913d6140c2df84eb0e761ce4038860b021e151c2d3822b027216a2077c7370e16397c10a8a0d14220a1460b82750f562df45d381210c1a158c63e8c67043632fc10982191a8e22cc6eb8e0318ae35cc6548a190de61e5c04984a507ca092440d8811061213c427b8c2d046a17e40f481df1896317c6388c87193a32c416c830f0502179c11584190d12182c0778e7109d61d044ca84e70aee07e2140ca150b5a14a403885a70b7208ac11e823081270bf417d83e480c713ec5078007043632fc6548c6718ae08545068a11050a305c13a80a10f5602ac5be8351068a0d945d381210c1a313c6308c7518fa322c2b18ca1196a0b9400586350c760a241b182130432088c1408c2d0bf2312c62f8c71190e327465882d9066a18fc14d80ab0d96255450c843d01220d141b1835f0426086437986f706ca08545068a111a8e22cc6eb8e031b8635cc39b80930e161c1c147828b051a0c3c73889950ede39246a084931aa60f8c3dd8643021e018c3eb822b047607e440c84f109ee08d41e28466850302ac1a8834506c6001c50882130432088c14d82808a3f38cc33586f50a033904721843f1c4e38b227dc28f05161d8a252c7af1431119e118829d8f7216e20fcc9d11b3228442848d331ab634ec6b48d4f1afa35943268d7b03f21c3411a8e150dde1c6c279429b93562854240828f051609543af82f5084202fa140ce5f000e086c65f8ca918ce315c10a8a0d14220a1460b827501421eac0558b7d06a20d141b28ba7024218346278c6118ea31f46458563194232d4172800b0c6a18ec144836306be084c10c82230d96351c4598dd71c06370c6b987371a661c2c383828d0ab6148473889951c9234fc3c889d1139e354c40d88111b32286432184f10de6124c61683e50bf20bec6258c5f18e2321c64e8cb105b20c3c69d8d4f0a1635f43268249046a208c0fc8d5b1286359470a8d7b0e1909263eb857b04f211020fcc82303da077c6ad8d651af61c3470a860911b9024e50c86f30f2209ac4ca846707c9001e05580070bbe283a039c2b70545001e055800714d2081c013828b0ec5001e507800701560d441a2836304460a3c1458a11090226ac50a825501261d7c17682f50842011c05f822b044201cc10341d59c5a38f20d0cc3f03423102048ca1902020fbc1ec403999261d2c64a4007941e31f40558351068a0d945d3836306be32f411186cb1a8e22cc6eb87ab16fa380c62b8dc31ae632a43858707051e0a2c1468e71132a39245088c6713a2272c4e789c30ac6366450c86f7092600e4216876f0b1a34cc0fc8943050a251470a81210c5a028400586350c720a2432080070e160a6c01b8d5b182e19243068c4f18c231d46458ca1196a0b942908d3f1aa635a46be864d0e1a35ec6b28d4f1a760c3c16c8cb1193a321c638824918bd001e00389cf1432124c0fc84a703aa0884048875d040d001e50a87a504aa024c1518281000e088412c8207103604e4135822b07ca011c25c80d301790a0612a89cf14320d8c1af88b30de61e442d2847d06c20d7c40d82b514450926625821f985a17e20fcca0d050200dc3ac812b03af05b435340398e0e26544e78a19092602ac1a8828d1c9239c4145828f068a0d8c1af836504461b2c6a388b31b8616340eb843d043e34cc3858cbd195228442b18c7d18ce315c4e78a19092610f414082850f6a318463a8c8b194232d417285211a7e30b4157800b0c6618e414486411aa6190c3d58ba716fa04843168c35094e1bdc4e88d991bae380c6b987b1040e1d6409c8141182e08ac2fc80471896317c6388c87193a32c416c830f1a76353c2858d7d0c9a07e4048829b0072356c6b28d7b0e1a385430487850a3d07e6699870b197a32a4508856318fa319c62b89cf1432124c21e8281050a1ed46308c751916328465a82e50a4234fc61682af001618cc31c82890c82354c32186f703f1087e50a87a50f7612e401980930f89075e69989cf1432124c37b84a513a2366450885631386272c6338e490e1631f45d38cbd1a8e375c3d58b7d1c06315c6b98ca9126a05041038221185a1f1c14281210f6a0abc3168c61001630d43198c750c72322c1448ca10c8232d417285211a7e354c321829d1a661c2c65e8ca91422)) (q (ReplayFast.packedGroup 6 0x1c3615c870c91cf27344cc442781620d12210c4270842288a471c6e31325238610b8a2291bf17f416d48dd942214c446dc7850a2923666e7835c91af10bc25548d5906226ac469c6db0d852346418886a919f02d411548cd815602f2465c6010b3d01c60de807090d726ac36d886a91930434118437b86f60df411546898d0e1a241bd822a81ab284406a82da8f0f28443c3860901aa086a44bc897142d1c1605985a6821b043407d86d70e09195e32b865c918f34cc69d42b5895e2862158c2b1056a288a462c3050652127c0c98c2a918736dc45fc81d1b96116245ec9191c75068e61f81a3188122ee2cc8a930b3522e60e58234916f285c7098e1b1c6619ac336841d0f5e115c31387c58f8a14ca173c9b505cd0ad66ad82b51ab922d63de85b8856335741588d5a915f356c53e8d5c8c5f18bc1a348ab8cce24c2451c7d90741226e50681611476057a240c48114210a964aa82a4826704c4099822a912f18244a184b681ab2af426540d18de6034406a84b881930324119489598fa158c6438c9c8e07203c3814893805a1252289c513141d224650887850abd223e508874309fd222e50b89a90fa11566651855918fa321a1bac2bd091a0dd23a6c20b1496080a01cc0390e9a08d242ac3fd1445125e71c8e3b080a125a3abcc930eae3252305ca0d042a056a07bc0f70c1628321f8c3f108122864119891510a91b164d586c4910b36ec43cce411b9e38c41ae8877901e387a43aca7105e121be1ff8907143121b6376886b93a2266a434ca1505ea290417746c5942a21a412a86c5142d090e1218a2490d328541ab82f490b7216c50b4867810a0c62430c7791421217e3c080030465217637189ab1335216e2db8aab09612166001832d0465215e4d582da90ab000c11a48539352266a0c2ca0f030a28f40c348518be206923bdc79f0e75023604680be81e7284407980f105b626a450b4777941a03dc0ae45f18eee1dec0ad40f781ee17c450b484f9a8e359c6998618908b0d3416486ca8363273c4c841a9987e31040d481b1046512f62e884bc8deb26a41d18255142d16b62e38aa10b950336066823285d728541758a7f05d9147e50781010316061224cc24104690da650a84990b590d4e1a983690a3d0d4e50b83691c6619ac3e286f481bb0da41a98e051ad635f46b280dc84eb0a146168a0f141a30640c98275186a31223aac3690ea920ce1b486f48c4b0da4312465786a6195a1a3ce0506a60d1a287c3690a1d146e1428e0506a609f4385851b1c5d11661a984588c5b0a1431645238e16148a149c2850e1609f41498d50861f1c2c18745218e161482320c70b0c810abe14282ae904b0a1413a425d84fa0a1412e40a1850a02822f9c27d0e160a142f98d9c860f0a14385827d060d0b5613e870b050a0b52309c28504fa184a28cc28504fa14622fac27d0e160a142fa433f84fa0a14385833f1aed17fe13e82850bfd1506142827d0a810ca6142827d06510c16142827d06090b8e142827d05c50486142827d0241145e142827d0a2e322231ac00b0c6918ce00586328cdb0da4336443786d210da315c3690c5514ce1b485328cbf381432f465d9c0a19721aec35306b90d9e1a98dd506cd20767028e0c901f3814707480d821216a2401c139027a08aa3feca1504aa0d2415c82ec8eb724f44a08a248eaf1d6c3ab82348ff3284436a87ef8e8a09921f0ca19046a1a643e7845084d709ac1f047ed906a20dc11847eb939e269c4ca47e9942a0ae41de84408a13356c2848d5c8fcf27c42ef47e585160a3c11547e38dda27444c846ad8d5a1bb229bc34d0a6d1f8650a834d08811f7e5de85d917751f765be856916fd1f6e50a8d8508da1eb23e8c6990b251f1e112820a8f8b390472184af1c5238b23ddce390f0238ea3dac27d050a0ca461647b1941e089408581868dd7107431384570f5d097e3ca86eb04bd1eae13f89308dbb1b7450846f7920e100450c46318f7a12da005c2850c621bdc615856d0f56002a37bc2af001515b60c98c16850b2f742b68bdd17be1bdc1428a108def03dc506456d942e17c45ef43698ada286437b8a0e84fb1ec413e84e306d11ec65068369007609f23d7ce9b05bd1eae13a80a08ea3027411687588437086c3a882da8f2305d40b985c284e709cc50c47819242247c11a417794221d1427f81770e711dbe09f814112651a460c586908ebf1e9412982328ebb151c2a28316887b273c4cd4435887a10d449c474b84c20c842f14249849216c2386c26906c20c72382c2310c520f120aac14702aa1712377c5c90286170a361c9d113291b0613c853105e51ade54d85968d6714e436146a18baa175c5124499953a126231fca1912aa273c3e785b503da206a2f2c2790a6211022eec55b153615da25fc23509e212fa2edc5d10a721722031ca19139e255431180630b61163629f85e48013272c004457794221d0c350455b94221d0c30384ea8a6b1f6447e44f9942e13c427b82350462180426f44a58baa1e0c2ce4483941e042c40c881b09fa10f40bf44678f161e14103812b141906de16d81b70b7d0f8e50887850d810d661ac88a314290cd6278829a861328440d786b68537151420842818faa08c2033c07900cd09260ee85b28447120c0f441f98e9213fa0f4c47108dd077e2ee85db144903be1ed83e304c2) (ReplayFast.packedGroup 6 0x11d451145959232165432543538b2a1eba1a3c5950a420d4c3aa88b8850b27243ee88c484fb24643ee89c912360d1c385827d050a17dc6e348b78b2a22da509c5950ea9282e2ca835281bb24642ca80dc8f6b27243ee87b490671654419451b923227243ee891b0a35187648c861c852727243ee891b0525193648c864c88b7246422d425d8fba09722f9c9190fba272448d85f285ab27243ee82d48c271f744e486128a331f744e485188beb24644e487dd123617d219fc7dd1232272419f45ff8fba17fa2a0c7dd13921502194c7dd13920ca2090c7dd0241127e4e4849e8a2f27243ee85168c6b272431a400b9392002c6318c7a883b165420e44578b2a115a504c9191af5281e4e48c60940b272462f4a03923235f2500c4bb116927fe24d85c893fb22b427b881093f7140c3e78a971152205c41087209277099449d414d870e0532369c7430da527e607885a8927716fc2e0848112751bae07b82da81b30eb406c83a901be0eb2183c9c912321f74183861d0c660cfa315c5950c561baa4fbc763033527d64a2823f0f0127ce07b85b693df327c634861093d310b40ad49e793921f742ff849f0ada0ca24f2c61113c7185416c49df941a00dc4ef49e19352238a4efca0d01e22776215815881131b5434f40878112021c0b040fd81fa03b42d4472f88560a8a319c8af1a8d16562ca8a191d06276474245959d06124c7424587939231843194559991a15620cbc9f1132d06560ca8197017d069e0e6872e80f7151c03d85cc829b1bfc2c38595029a069a4edc12f141d275e16d81a70b7d274e07881049393315436e8c56938b10c44e249c790ee38c24e2c42b1383285c48184b0937f1864271c6170a4500ee271803b1419019604182bf00c926f630f862e86370c6c524831c874f09541d349bb81ea0572182c7dd174e1f7c18242e38fba0b8a4dbc81d1aa526d604f83448dbf1b7c370823085c71f7c17149b38a8a21ea4d8c68d0831167e333859e9177166c2cc88bb00761e2c0ac479793561b6c3cb49af864a01ec02d49ad9ab613246ae49999ad2142c6ad8d5d105a34ec4118757130f0b6464e8cb09307356c24cc4991ab9260615d822a92eb03c43f24315862629fc18a496792ce26424b9c7db117d0f7e50b836f07bd1d2e1de874b063201ec11949718f1616f407b815891df1474477496f9ab60adc6ae496d942e03d41f783a691f715ec47d496b81e20ea24b4c2ed00b20bd2084c10901d50b6648d82d88a47246c29142e592360b9231ec91b0c790a2648d8288860f246c183433f92360cfa4b3cabf133125964ce86a092c7285411983bd049e0bca156c2ad10290ebe50b822b01e20eba4afc49100fa0c5a1d7ca170d4612e41d7495d8e8608d43a2495992aa24e24abc9eb13da1a82340ca110a621a024a9c22504051ede17a82f1049e1eda4a7c47308ee06424a6c4770955013e08583e68097012c027831280ab0c7402a83128e07122424989968c9734ec6aa850b0c8635f43258d910c9e369432b8dbb0cc2236438188329297159c3bc87728f5f36346d386550cae1984336841d0f5e115c31385331c8238c443b88d91b7619d42ae8d988f2732842ac85630f251dee10384850ef5252619884ad000612e24a3c9a91421251643786f704651b3661f86cd188120b66ad882d1ab922e67098e1a90bf1bdc42f457d829e22e42be493f9c4e0efc714493d9c7a38fc2578e150cdd0fc671c8e3b122e0fc249dc3a901ef03dc50846e7942214a437382da926f001411a485f90de217a495c78b05b517a650a887f0bd1249e37286e7046110f636d843c92470b444c84921890211e44cb442d885a10c450b89431419246e65f878b197902860508c2d186924666b982d11ae10fc671c83f11c751d9e3b389551431244e50889a905b5244650886e3135614c407b877905b5243e240845f132d15c601481608adf15bc2b88230832306440c68a22921b28943a389b30b7d237e49c8ab7126109ce50889ab0db613fa134ca1904e610ec1348a850b451a0650889ab0f0a1b9446f467f8cfe1a0416d490b9c8236947188dbb11b221da484cc190c1a28346248c4b032630ac2fc490781560854242c485040d23ee0db823491f31e542b385c88e731e7c11287388d3b27c43ca85670d3923de4f8827f0f2a23d62b3877291e736dc6dc855d1b32187a211c887084523c601d826e8bd31efc1b44381820617a21bfc7ed11690a6e1bf8381119d067e456829a832f065c0cf83bc8bd30b842f448ef9aca0aa4427463b934e203a31bc63b0c6e324c64a8c8b14d631f2476ca17135212da407c993158226623d0cba70fba048232fc78b0f41197650b8455144a26c42db436786ce197a187c3670cb90b6616c830e855f0abc62640a18142313a32fc80f0cbd14864078e2088b311646d98dcc8673148438583391a8923ae2908d40903b148469f445988b220721aecdd106b9233e05988ce8f171e2c50840ef81de28623e8c7d1142d15564d5855490d720c443542a5854a2862362c4810d891a463488a0c8bbb177450844678ef2119a42ac5670f1a17542e3467d8dc214a433e410d8222043224cc823099220b424c44cf9c7238ec267885487e3102c1f843dd837602cc16784b48197286405280cb07b91f0e12b8a070f851836316860c91d30ae41b082690635)))) (q (q (ReplayFast.packedGroup 6 0x30645068ba70fbe0a12286ca1912061f3c2da445f8252299a1f0c8c501b9045e08e811702360f8222aca090f5a22fa07cca19142203e44f8843c87530d944da426f8a4238c20feca0d13b6283c353816d041d05e60e387e482d31c84454850281f3286450889ab143e03e40e381c50fc903e63b38a19142210f44d58a1f059a0a1c5078531075228343b38a19142210f44d58a1f059a1b6c6cc8a9104de03e4507812b05ba10ac29889cf016602d42b4837b05221f9449a80f10b52043c0bc81690b62082c4e4815d03fa1e2c3a3803b12ae17821d4c2910a1903e650889ab1432287c07c81c7038a1f9207cca110a62286421e89ab143e0b345068287141e24bc4ed842b139e1d9c28680b3016a0dec07c89db1432284421e89ab143e0b744978531123227ac4f68a2f0ece28644e78a3914221b6c4d585dd097a276c2158531016602d42b4837b0fca08f407885a9046222ec0878123113e16c4252845481f30d043f280f10b521a141d683a9021e03e422f85b304d60332286c9eb13da284436d87e709861e2c45985030b7d09be50886db1356285c2ee8a19139e287c21e8e13147214342988a0d174e1e8448c84bd04de34cc6548c19104a02845038c6718ea24245028c710ab232d4172881d142214c448c8a19095e370c2c38637051219042b18e27125e28bc49c860f193a32c416c8d3b0a16355450186430c9a1c1c5068a0f032630b44ed8a110a6232a42b18d3318ce306472482dd1726146430b852311de28246c98da50caa19d432b88d90cc221dc7188e410a6610dc20e879908ae16042878e3d1c5a386c45f8755060e31f455e82250462134c1058123119509be36b8a0f097604ac49a8a2f085a08c426984f711e209bc26e86d312e223ea465c78b0b39209e6ad88271ab91b5e36b88ca958f306450688ef0a46185c30887df050923166ad8d5d105a2312477cd3311dd2b1627885ac958709ac18a4ac1941e30b40c98518957b06b450780d5044a1e2c1054939983228345078c2d032624e2457ca0d042a2772427ca09115e213a16ec0ab05b90cbe6a78a9e865736b46d7832b065e288a55cc2b9017e016a4eeca0d006e277255bc2b9017e0c720eec1ed03b9034e06980d0942736ec32b88d910ee284a55ac1310fc92ac665a82e4955f042446747258e4a1cc44ca4aad86ca02c415084c2928b38e44a28e3a893728d425e849a8193015402080c8955731245024aa981661f92552c13102112a8e42c862e953f3594504496f806e182a49cc5f9093d23ce49a8abb127102b61b280ad098515066a38d331b3230642a08523109e28246c686751b42236443b8e311c8214cc21b841d0f32115c2c0850f1c7a38b470d88bf1b6e23cc4b78a3c8b2b351c6998d990c2e148c4278a091b1a19d46d088d910ee38c47208533086e10743cc84570b02143c71e8e2d1c3622fc6db8a830ea912666a9864308b634cc6cc8d3b0b2a353c6d68daf01ba227424c8d5a953b278c2ca44999aa6190c22d8d331b3234ec2ca8d4f0662126406e48339b32142442c8d690c9e280c32b8d910cc236944194a99893e31ca136c26b04d92a565d387df0a2d2a4e24f861095230d9405884c2945b14e45164a8f8f322a362878a8b8b02115a543c523117e186430e8754937f26fc30e4a83983228346d68daf06620cb444e81a914de2a0630b852314ff18644c1861c94fb34f46a740db9aca28246c640d781ae036c0af49ef9b32322c3c98cb505ca20746438c9d0c8e354c6588d6905b2280c69d864d1a9e0372442cc7313dd20ce442883293df31f444a8c8713dd29ee7168d8d14ef386c53acda1118529ce65882d894e3127c6398c86819b0c7402a80cc94df2e4c5d387df0c2529b646c866110ee38c47208a6b8a6618aa479cc19141a36dc4798331065a18740d4861914d3150429146fb8df620ca4face3913ea38ea1bcc9f106f11d566c78da111e61d546db48cb8c52232a4e4c5bf0b7a1e2c4e44a678382274a2e0c6030b8110f64d5843c94c327c44e6885c94bb186430e4a598faa24f252bc82312791b6636b86d90461238e4d588e28f7312ec4fe436987121ee41b44a5399261d2464a4a51915a15142e4455d84fa17d46cc855d0c5d267e4cf8994853b1f2414e4a4f9ab609646ae4a4d89c2174c2f047cb8f960a7234ec6ed0d391bae2d283ad09021baa525c4bd0bc1292650889b9148f182406a4a45956628e2131c9b904c528a65148a18948722cc1b28a348cf31ef433c4a418f1603ca51fc8b111521152325c4370b02192a51ec33104660cb66d6832d1b5d28e608b811b091d28d62ed84be9467045c25f48599b5a36bc19888590959046608a8119091d149e293858c94631e2c10547d1942e045408c86070fa1270650b87bf138128be3de87d50b71269e07b8a17134e1efc26f89f303bb077449e4a2d8236046425e85cd152e176a515c7d5102d123e50c86990b6a123c3e786230469166625e8598945327541524863847e08d20ecc93d03b2218a513c78914431e0c5124a1f8db6273c4ca4a1d89ee16b250dc53f0975272607b815e927b205c54b881a92370844110820a92331b642c648c5904608d245cc2110fbb088410347af8c5e09f43aac46d1b051c2e3a287430e42208411a464b883a115c3cc46279432389c716893c8bef189c22b447188e2) (q (ReplayFast.packedGroup 6 0x23646b2836708aa0d1a239ca0d042a277c3f243d3897a134c2cd4383942214c463380f9195203142b18c19104a02845038c7518fa322c6508cb505ca34cc2c3863705120ce44d586db132a272c4e184691c5239c472483831422319c65480c50ac6306441280a1140e31d463e8c8b194232d41728d33103a161c31b8289067226ac36d89951396270c2348e711b32392431d89eb1b862a443d08909140a31c444a8cb105b234ec2858d551406190c32682871a8e037c6a78d651412364c6d286550cea23641b383d28707285c70a843f1b862a443d08909140a31c41438d4713de356c6ae882d01be208c1c143d3868e22fc3aa861d0c32148c30b861112710eae3278da514250e0e3c488fa86271e841718751172506a650880c50db626ac4c989eb132a272c4e184691c5239c407c8e4906260ae46c182cf195228442b18c19104a02845038c6718ea31f46458ca1196a0b94699881d0db6370c1d98e390b0e18dc14483391356366450682871a8e037c6a986491ad2116c5018d911b4a19540d483730fc906a650b8e130bba115c41982d9003a008465881a9112a31c45028c49186a30b2189cca91422158c60c88250142281c6338c7518fa322c6508cb505ca34cc40e80c50db626ac4c98dc313d603e41d98e390b0e18dc1448339132a272c4e184691ce228347248a910f4224245028c71112a32c416c8d3b0a16355450186430c9a0a1c6a38d4f141e04ac06f87a1121228146388d33183220940508587140e31d431b82891916328465a82e5067238a46cc89ef1aca384c70a8a09072e364c4578da5050a195433a861111b2185c1b38a87068d037e50885311422356c6ae882d04b2208c3c188fa818b031407c80df142228342988a0f14b604ac2ae86da85ab386c2998e2d086e38f4073c41d151d037e06281bd141a03e41c28383119e08241128a0e818b03140e281c70fc903160628c19104a02842c38a0718ce31d431b8ca9051228442b18c7d1916328465a82e5067234cc40e8a0d01f20a1c6a38d530c860b341d58e29091236643b38e4908de370c5488ba70f4224245028c71112a321c658899905b2280c69d864d1a9e283c2198a5b087204ac48d82dd17260a1456386111412364c6d286550cea23641b380df04d60eec71c866101ce04ac1668a9114221b6c4d58531155215a405980b5052226c4075893d01ee269c0798a1709a21e2c3c485dd0e8a1b4c10584bd09ce13c4414879f0b8e22c439040e78986177c616835f042e11c45118e1308e6360c2ca40df8256246c24482cd08de0f9406f80e70256284424482cd0db626ac2988aa90ad202cc05a829101fa26c407580f7134e03cc50b84d10f161774369820b00061e7c52180cc81cf130c2ef835f11c1031607c8287075638a41c280c5038e1f92062c7df142214c41b78a1707060e144678e13076638e41e18c19104a02842c38a0718ce31d431b8ca90512158c63e8c8b194232d417283391a6620746a38d530c860b342448d99141a392410480e7185a03145d387a1141e24242fc8433032604ac2ef891b140a127c16e878b042e31c4442860f0c222e4c658899905aa0b645018d3d11de14743268a091b26369432a8675061e198436d84611b86130c132859506be1d246c18a23017e0f4a062c365018a0c4a265c5e3063a1d74459841088af34cc69d8d4f0932195c71c8e3b0f4e10042d243d7886e143c20e85810622115c16f43ab81f228341d583c7059a06f43b383d701560b743fa820913b624c43cf856087af0f5c0958a0e87af0f1c508853107ae132c4c6855d141d132e1e38287037a0f5c3b382911262132c0758aa908f6283a265ca17145e1e645088531037a26ac55485690b5203dc4d38a0f044a157410589270f16048c265859d0ba625723ccc47b141d15864c680068abb06f423d82251552082c52085a8877f03dc2c943ad86be288a1d5c3ab141a02ac10a8a0f0e0e177a1d5c2cd1522284429880f9077e0f1c50683ab1a6632a45088c6717260b8c4848a0518e2225465882d91a76158c63e82850c22185c29188ef1412366460c88250142281c63a8c8b194232d4172881d0a16280c6c98da50cea161c31b828906723554321864d0caa14c448c87df174e03e41df8e39078e28343b38e4913720eb421d8a0e875b351c6e188d906ce283c0c9812b185a0cfc3aa88bf0a42198c1d686db13da27ac2ee855d097624bc486455d8ac234cc16684891952306470d8e1d1c2625c46c1855d0c3e20b44da45619c6639042998437083a1e6422b85810a1e38f44e98a110a62356c6ae882d104e23143d6882b11f614e42e885611441274e2f989d3059a1224236862f0ce225c470949d39b06157428d867106620cb442c8e130d16049c215874913910eb621e8a108757285c1d5842b09020eb407b80f101aa2aa43c58a0f02f2177a4dac4ad0c5d25c634381c5038e1f92486c6290aad0eae1d58a168b4b366442c85091b76359446c8a0910ee363453b8a0a8757169452a83aa867f34cc3ef833e91e304a44e9467d8a7e19f2355c9f111c5141e34d86ab046906be50889ab035e16c40df81cd09a1047e550811e88d326ac50f41eb921a28420ebca0d025607ac0eb44099c7238ec234840b0812141a465c6a702c203dc25b48bb94321f3c0ee85b48f5b1f3c52b42859726) (ReplayFast.packedGroup 6 0x6641194099818e02624e4ca1707fb250c25b43f787fa0fdc51140998132168a2c3cd3b0a16355433c86431b4a193432a858683ab2864714843f03a922f61238a248e1303fc0ed421f843e15b45554591917a38e20aac70902aa1642416c7530f6f13f402185c2843f183410f864a85b336642f18675117e0d7416c47a198ce31c43d08a108c8b1edc50840399a8e19243228d5b1aba20b46a98823103a00e44dacc9d05c924e630882e3127126c621688f28ecb0d7c37947618e8a13b2228c5b515661142387c7650ec224c2303c1150c0e1c3a4d3c83711ed26663ca8a34931b1bb44e781968ef7085416e80ab0dba1dea4bac98b126125c600c801700361e8a4b7cd690c9925766c1861e92af19c424c493f94de24aa49dc569145924ae271856314211ebe2f987ae8eb302ac3ac491992de2832486c6a70eee24aa484c78b0a620b6a40fc70705b91c2e40f870a91df044c256489594e631c444a48e18f9e23f245bc08100b50c4629c873c85bf0c4416f48b58e9218723dfc7bf14211ee616687b8914314fc2e148679c52390c25784729067278c2b147b986ca1ee2417c8cf08f520864758d528f8f36e41ae47bf8a621de40db47b9891a219a3dbc5310ef203523d0c60f01bd1c3e36a86d30e1d0cf650c89cf022e1e5408c8a3485d30ba419e47998eee0b6a08bca19148a045a3cbc18b0c3916be44a8a728a7b14bc29e85ae8f0704842fc47559ad219e2374ce1d1c5a390c299843705d21d5419e461b82561f1a2a4c2d70a9117ae27385ea8bf71ba42fd861b0b3d1d7636a894a8eaf2a7c07c882d0c321d5c27147559516143c71e8e3f087e384c33747299b4e36ea392c26b07c90f5e71e83d68bd717ac2d546fd856e27d237dce3910be38ea357c521116e38c421f8e410cd629aa0a6ca150dfa053234eca1506ae1eda008c1c5002226c21bfc10302220dfa31ec77d0d390ce631e833885130a2419c46418c7a190220ec2890c810c4620e831085d31074174464d94061932355ca031b2519e65018d90855f0abc50340a18142281a172ccb705c9192e6258a048927124c50c89d88c3b13fc4e44617905e19e21c0c0e90701117e1be845e8c2b149448c43d987b22862022c4fd0089178e3aa87da877f04241df880c8b4b0b141a686ca8b2b20743088a9c84c7098c5084589943218a45144073806a01ca173c8a105cd161e32b8dbb14d9160664e89e28ac31f643dc455d8a7616ba2adc6610df5150624f860e8a4712f42d744d79166130a254c8771c3638c471684999c8211ce71e84578a66143c32542d990ee386c7188e2d1c8238f4153c53307ad09d6357835c82bf057c51b815c83fb09d450241d99212281207ccd671411031606289f1018a0b6406281fd054e285c0ec80f883fb28440fe42d98d5628420fec6d50f2a252a0ecca0d006e0854055870703f903e650682a7142e10ac07c80c508e634cc60c88250142161c5038c6718ea18dc5c982e31212281463885590c7a190450880c50ef214c407c82a7141a285c21581d9095210fc70a8d9918fa22542b186d5196e1bac49d82e5127e0eec3a28743103a21645078939087618446a38615118a354c16c86491ad234ec5018d4f0c9a35943278a091b26369433a830f0cc204ac22b447394221de42988a1703b21b5449d871f10b9115e6cc8d931b4a285c5068a0f032630b45c9842b095210fc70a82cd091239243ef845688d325d434244579b8624441ef86851b0603342a08365174d0a9e07c80c5054d1156500827e854f28443bc85311372122436a855b01aa18041534383859a2a42153c6d5059a1e5433e8567129609fc25d8a91116a1a941358a430ea6126a0ecc36f0d5504c650682150262277a06fc5631939031606f84fb01f2283406f80c5142e0a2c507812b155e254a0d4ca0f185a064c18340c981920c72062c0c5141a037c508853113561d9c39286db101e26542ee89c30e521c7c26882650c021e2c15381a9016215a424d84d70f7e12ec352823109ee17344ab8589104207620d4c4850256283a06fca1118ce03e465480c50ac6306441280a1140e31d463e8c8b194232d41728d33103a161c31b8289067211a47148e71141a39241c182b9059e360c55a8499141a03e45088c67195203140d48383059e2ad415c8d830a62158c60c88250142281c63a8c7d1916328465a82e51a6620742c3863705120ce44d586db132a272c4e1879708d239c46cc8e490c7617744f58dc308ae037c323845b054e351c6a98d69140636446d286550a4602c42398b9305c6283c484822d140a119c6388265112a1d24658812705b2216469d84548a47306441280a10b0e281c63a86370512158c63e8c8b194232d41728339103a191c22d8d531ad2280c6c88da50caa28343d08909140a31c444a8cb105b234ec6a78d651412363433a8da111b20d9c1a388bf1b6e1d546d6894910b20be41f280f5185622bc5414457818a370c31d89eb01f228446338ca907060ae46c18563183220940508a0718ea31f46458ca1196a0b94699881d0b0e18dc144833913561b6c4ca89cb138611a47148e711b32392470980df0c8e116c1538d471aa635a45018d911b4a195422b82d9196222546388a0504e9126650b8e15087e11cc5c982e312122814638889519620b641538d471b86126222acdbb1a9e))) (q (q (ReplayFast.packedGroup 6 0x2b4e481890514692b4601a818f02b5216e4f9885b096210b40ab4ac7958e283a0a5c14b103512a633084a89597097c50b89d113e22b2c333866907f6214c5084acb93e20874508486d907227c44364ac98ef217b2563c43b02fd27e650886e309d51be645686f88abb2e9c4f3452d8a5a1572453c5d7114e1722473c4fd0ece05fa28bc6670dad0dde0c8889a84bf02cc28b825f016a0ddc3518a1913e2239c41d883904fe0a444d348e78d4628644f8837b11ce2842487c4bb134d145e10081f5121e196c5068a0f0a2e10ac3484517921e283c32d8a0d040207d428b818f006a1a9a28bc0b504be02cc1bd89f10d46243c32d8a0d016202ac5c982e30c5a02840058ba70fbe087c63b8637050a31cc2ac8a0f03263064616851701be0b9419c86690cce39c471383771c9236644fc89f10eba28424fcc9f907220e2c6338e151c72370c30388eb1a66161a4fcca1504aa153a487c25f016602d41bb86a313e2286414889a68d27124c48741998cb60662012c097004a08aa1faca0d08562b1c506425f852208040ff80b3051a1f9456489f1047a040c4d389550cb6283c506869313f2097c087810707e92b2650c8ac9141a18f2564c9f9020e283a563c6910d1e0ef401a86a6957f11e41ce459585ca165255ec48108f2019a12fc9f911e21a4c12f4ab59c2a21da559c479057a1234237403f941e063c01f469381e210643494aaf84aa1532129ca150572094a2aec5d111061572523c25704aa12c24f3cc2d141e2e4c3ef89e68d5f236445f83670d5d1c9650a806f148d182e119868b0062182a0bdc81907721c920b5c17b0b8e05ac11a46278c4e056a3b6c76d143116de12b8255142e1a642db47579a9e2a7c3ab8d5c940738c43318a02924f1a3c44d4587942a36142368586873b12241ce4687858a1a1a372c10707b114f646e8835106e249c372823709b10e2636983890a7a08d2431c6c910c6031a553c2d708dd11462288a1889570864255450d941a04ac48c40e59432255428640e3942226ac29885be811f023c07180e514452a861308321062d15f65068a170c12250c50282e10af92a7650a834d0fd12a3e0e289f893cb28446338c7d0ac62792543c2bd13252a164d48066950725444ad872094cb09e413247f9942214ac3fc4a61831603d40b14a2f859a248a502ca170c12250c0f249b18f6214224d3c9551261067e101819e91470a1c4514103820603a43d5c9550f5526461e7817e833f1e7c0cf487590ea285a473c9cd11ce2afc4c84757953e1d5c4118d5a92c322fc47bc46d1b6d185e3f886168e67043c0858732889325844588448907b00ec2ce480d941a03d40c5815e8ebb1fb4471470187f61312056c2a101591b7e3c5877904090abe1578c3f0142209460c8c1714ca3102160ca15058220f22b8c571141918ae37689a6829b1c040a646078c5628422f6c6ed11ed0ca61948a048ac30ca451744a1823a181a20fc0e90ac10aee15d8a1681ff03fc50742d3883e26c210ec7950eb907064188a6081470e140e0880c80cf265c568899280b30b4c0e380a300cd004610e8058801f003c008435986b217b21d6c3ad156d0dae3348a1104fe1b7c292836a8223040c08889cd094129de00d8017018d1ec6010801d018d07e613c89ab0db607e21d3ca0f02561ec20acc4811356136c50a8a85074d02ee05d815883031d9c0c04a6d943212442534075877a0c6a013c097004e01d20abc1571419268e24082ec92cb268c4b24a6b829e0692533c28d1c91295e37189a9132d144650889a90bb9034e52b8a10807f00fc0c140d1941e08b428840cf81a2034c06784b894bf28541a6806b05d915c634582330ae2060a52bc52b0af5089e1138763040527f63f989fc8ac325542b04a5584ae0bca015c187005605fa524ca5f0301291e19282f0948b250c01b8a0c9483285c30489a903c9236e179827911b628422f0c9a91329165e50a83570066258a15dc6091352164a141c46d1b75092e50a82bb04960bca0e5c5e10b3a165c13c835905d906fe0e581bf0505169605585a4947309ac3ec8316946f28541aa847f04aa0bd206fc0df142128be5028a729453198416c4a219b7222fa429c6e310a5215e42b8a1092d70acc119425f821e097a0c2ca0f0d1608cc080818491db1a2c0c348758c1223b234ec7210a85189e347869c81ff062c07f8186854f25ac50b41a79c4e387471686271c860a9a0d2c1a5034e08d202cc35b1179014602c805106310bbe50a887505dd087e3168a0f185a30d410f4a1398e232343c94a0b94221e145234a0991660d12503c25505ed2816171862d186a2aac639851701be2842501ce410a5314cc2944a01928624ca0d9c795036527be0c780ee93b738e471d87a708022162419c6a111f10ea615c83a88c571464419453b915a14ec43d415f82be2832294c9f10c55068650885291491031e61f8c41141e068406341b18dda06c24ecc319116620424e9c8cf0ec6254a4ddca0d077a1a3c4dd49cb8fb222b440848f594321a8c1f248bd88521f0239fc9cf0a721cfa3deca11135216f2367c2270ec608222a1c54311791abe71486af143115261168548899b285c4a184cc8c0b116c32744cd942e181448284cc84430884367477d8f7a225a2bec57d0b25172e37189ab132517162e58aa70b8906663be88f4818f) (ReplayFast.packedGroup 6 0x370c40e8d530c86015416889e11421015602a89831ad2193406e8d4f1a76319c30340259432097c50b80b501661a344f880250926295c5084025959628640558b9305c618b4050821f18ee00fc14d825f142e02cc05a868d13e215441428c730ab230645068e711c92370c00586371c5222cc6cc8e13040207ec0fa8025012a0edc13088cf1c7208f40308a0f185a144c2b88193152a16a437680df05ca251c19c89931422087433487ed142a0c9418c807d13ca23ac6998586804b07ec1008acb007e22cc0598a190536097c50b89f10aa2283450c8343004a01b4289802b019a168a021c57301621e54516403f808600fc3e786ed04be285c2b980b10a2226621b0c58d0a7e111212cc9f104b10bbe366886280eb0ae403a425984fe243a09ac983153d018e08982ee807f0a3450c803f0162010c09a81d113e2097c50b8a0f040207ec12c8a1903fe18f450686ed008607444f8876700c624c43878ad904fe10640b880f284b309643ca86ed141e14fc3c888f909fa201440585d50bae05fc47985750e65096613f821d142104d601f804304d6283c50c89f10d5a02cc05a813513e21d9c031893104b21bb4058804304be285c2b987c90a22266212cc27f0c2a284209ac3db020e08ac00081350c2a284209ac27f043a2842031c57301621e5402188051552170c11e8a1a807f34cc4f88e49185a0abc0058acb143202ac5c982e3043e31dc31b8e29141e010c6cc825f1c26285c2b980b5016602c43468ba70aba39c43ef863d0f2a31cc5068c190ab2064c3208a9501be0b9440e803f100e1fdc4028dc31a8e00e46ae85c31aa635a429f83610c9a34ec1e3403f9a6630b41578acb143202ac5c982e3043e31dc4f880b10aba31cc2ac863d1832283c5068193152a037c05980b50d1a38a4021825f1c26285c10081fb026a0b9440e8c2d055e002c171821f18ee18dc320863d141a1e5437689f10ae600fc6a3803900121ac46a9806313e21ac43ca80090ffe200447989410791018e6ae8d690c9a0964031880b0b5a0f244b2877f132607442f642599aba15cc3ca85db0c7a283401f82ef0f7627c435880091a8e1f7c7388ba71c92366447989411b8603746a78d3b06c2284441989c30a0904d650a863b106a18ac3bc8a1080c714fc40585c280872b2c0218a1901562e4c171862d0142087c63b80b1174e279c639855908960a6c31e8c19185a283c5068193152a037c1728d33103a002c31b833904be285c4f880b501661a347388e490f2a1f7c7148d991c2608040fd85731b86018c09a853f06c234ec6aa850b0c86193414383c6826b18f450689f11ce21e542ed8a0f0dde170c3dd84fd026a12540c5818f147a20246a380390ff6354c6ae8d690c9a193c32b855b10ee23646dd8a111b4a08744f086790cce0de2031cdc3050e15cc100825f142e384c565844b0086286471480ab172602c414d80b501661a34171821f174e279c639863d183230b45078a0d03262a5406f862d0142002c63b86370ab20b9419c8d33103a16a44f88e711c921e542ed87df0dda36640fa8d470072002417786b10f76018c6a9863d13e239c43ef86ed0a7e0d8469d85870a16353c263837f0c9a03744e185ed1ab635743ba877f04b1018e47c85d50bae25944cb840f0aea1dfc173806287931e5437688550b8e175c4b2840f132d00fe507843b007e144c1de870d11d20f242a3876c878f176c6a382ef0976353c3dd85fb07c10de63f68d8486c3283c5068193183230b450885630a0a278c3988c7d0c250bbe08a8a32832f0f1c4c840c388a628944ce899a8153176c34c845080c71e84172881d1422158c6338a1508da28340c98c191b0a124c6cc85950b0e31f4303871f174e13ac04280c301ee249c18c4043939e097c50b83cd12062414507844b040207ec2b989550522018c1e383cf02fe13f44088043097a1eda031c25f142e112c1e689550b66043c1488379141a11944818905141e27c4565820103f615cc05884bd103613f40bf81890826063c0c5893111e622ac3b4876b0cd223042e4899b032e151c3968a2f0fda118405488b306c218fc2ed8063097d02a605482ee888f250c22347b7878e0f3c0bf84fd1035119612f8a1713e2112c2328a5714210bbe50a83bd0466014417743cd879a273c4aa88fc879b112c3db8955021e27c4565825f040207ec2b980b5016602c4416810f142e0f32416c4510c521e541e3868d10c205fc0d8882d0975218640884fd02fe0f1c228482d89fa1e421e6c361141e16a42288795079a20b4563481b8b8e1e523dbc44b04be285c23289f10926295c508444b8896283a2cacc670f4216523b6c7b7158d16a615c82cd05a228544f8863a88970a1c22544df892612344cb444b8c7a097c50b857303fe02c44f8820103f62b4c225876712aa2544566895b11ce286440c85a914221b8c3ca84de8b53233c3b686ed15b61c0a225cad3141a07fc10086ed10362aa411e85a910c212ec22580f2903702c43ca857303fe097c3768ad30402206c26f8ad895b725942d644df942e16a407b8a110a2226a426f8a3495b302cc3f24ad7800a008400d8a1505720d2412789630a9e284413c84810ef206dc16d84bd01ee20f40ab4ad3821e02c412f8a170ae62b5c4aa8ad295af02cc50c81070fc92b4e4e7879515a623f256ac0f702ad)) (q (ReplayFast.packedGroup 6 0x1aea307c0c71531080e3cf879504051836069848e8c1728c4069460788f22a9a2fdc2bf1301027604e87708bf338e448e8e3a8bc736642f145f192de173c20544158eaa10542e7c6331a9d0dd60de83748b9312ec46f42e385c6192c61681fa8b8702c4116820286a7360c50a8e2906a505fe0bf8a0e8b37166c50845a9952630b43c1459b930e158a2cac5f10f311636506842b1219161e2b18a808ae71e2c56a4571817a159c2ec89fe8abb2e9c3ef85fe8aa32aac2b681208a7f2a4c2b683288a5b285415c875e848f091c44688890469142e0fd8a92894b1c2c369449f942214c44dc8a0a82f705ec50c41218242192c6168782888b0c4c54c8445182d076631a81d883d70d541ae8637008607aa20fc01f15ad012e0258a14815302a450c425d835a097220acd6b0cf1103e6b586aa881735ac32643d39ad21aaa100c8eb04010f364758d548703207410042af855e31da005c2af001502860508c7486bb028463b43558142002a19fc7b50c1d0ca63da861086271ed463942e385c61832173c2e30c590486090860c8027004c3f242e58256182a0a6c8350c5504ce37f814c821304cc084415982b2285a142c3290c0d09a63e783a082530af455f40eb825203aa111c2910829088641b840e843f0d5410f40fb81f6107a0d8cd33036108164f889e083b318dc0ec41eb95620a220ecc35d051106c60ec86410362306441280a118ce31d450981fc83b306c460c88250142002c31b8c6718e906c60d882af185906c60058c6718ea18dc20e8ca90c79066e3f9819a835b048431641a793e215420cdc4f7070105ee0858268808731f42b1804282471d14296411988562982072c3fb0fc5032e4f881b08133032c04c82a28193059c1ec40a381462842052c0a50191028e0518835106e09fc4c5821c81472844051823d01ca02cc3f240e58a7e283c09580a3047a263c56781190c0203940e387e4823314fc507812b014608f44c78acf0232285c29f8a0f05220a34051898f13160b440d689750ece048c1b789551431048e1488933085a285c09588b909860a3c145835f06c60b5c4d385310dbe082410282231432085c11081910de6117414b86ea823303940e387e481cb242410240a3941e20dc25d8a110a7e04ac146817b103e0e0c0518531106a134c50c87ed130a262c41b84f7121e25544ac811901ca1ac40918941097a0f4c25285ad113e210c4588a3f0d39028e05185631952157429f831303b204ac418898b051a05ec40f8383050a22145398c7d183220940508c7719161e4c55888eb032630b449f8d3d0a1634cc28e843b0d56002c31b8339040219346cc8da50caa19d46e188d906ce1f7c5c98ba70336319c183419b9b8620c46cc867511b2385443b8e271c6219ac50b883509a6286472487ed106e178c51488bf1c7238ec0d389170816245442c84bd0c5e187c6c18849079a048c487417b85a220c441a8acf1316263c29f855d0fda028c14688370976283c6168ca903fa306418985f90326127c4428a7318fa20940508c7719161e4c17288eb001618dc19c8201032604ac7248c7d046e32a460c8dc31b3205ec095881e82f72e4c3ef817b016202cc5d3893f0d1a34f4285864d050e0a2c3f28d4705ae03f40838d4f1422319c547843b0ac614c450b8e130d5615dc19f8d331b4a14242f187af0caa19d445f865711b238742908e330ce219ac43386e882f7134c09584f7046e07ac09588b909a613dc244836f142214c40cd878b042e0b6c0db80f7001e0e0c14387e5098610ac0e388b306be0d8c10482230b5a08843798191097a10cc0bd882308b907ae50b86b107060a2c26182d7116608241028a110b5a1e7c3c585310baa175c00481eb12820b9a0cdc205038e07143f240eb820e03aa051c28d037a1fb429f8985131e262c5678837106a066c2698a0f0256186c23d878b142202cc29882db036e03dc143857101461f922b8c4bb1432243c4aa81231176292a2b7ca110a62215a0cdc1bd0336283a2aec681106e20d43f6823709b114fe29f8681141914fe41b88350fda08dc26c8a0c8a77146449545279a8e353c21d44158ece105449a44e9942a0d5c37a82ed04ae095444b41bb86ca14da03bc06900ee0b1c0dd8704897f06d40e6873c894336643ed4493859a0e72232cd85142a188447b445194221ddc428414b82962042225c6d50f2a1a6a223ce391c76247c43782ef141a11160c98a0e8877213c54f4419892612244ca44138db614f43f540f9953e03e43198618881f1bc429343e193aa26ca1e7c27909fd04263b1810904550f3635b859a83f307e40ed43c98d0213621e3ca110f0a13a20bfca4902fd0f0643b8a028767270c4cf435d94262ac21a1c8830a750b665688a0c853710ac32d8a0c843f085c217894c8403190c32386331aa507ee17185f881df151445685ce81bf1de429889b90941037661a8aaa819b15bc4508230812b196c2a884ef142e10b43e64061805603bc0c34055837a186a025cd991b0a36346d38283061e1f6c1ae88770cc60b62021cc8b194100960588a19004a0f0c565803f11660f0402583b31c722a24724876701562e4c171862d0142002c3ef8ba7043e31dc31b80431c52366412f8e13142e02d43468e71088e27c46998a0d18320a1463985590c82283c616819308762a546a380df05ca) (ReplayFast.packedGroup 6 0x176c53787bb0b0234ec2e58d4f1b4a36ec18786611b86236443b8e311c8214cc21b82df1516143c71e8e2d1c3622fc3ed8a9f0bba2312153ce7113c217bc6e18a6f0b020a9a1a9ca79142a0ae450687790dc609540fb81ef03e6125431f80eb031e062c2f284410a9a1f9424080690c9a08ca0fbca1504aa283421582b90ace1de4371841f07ea0b6434885e5146e11042a68233090211f434982db00a203dc1b1835f06ed0226148828b051e0222056cd471b3200e44db845b1a760cbc1a9408d8dc61e544f88199141a0a2c14789f71a661b8c3ca805d13e22a5c05684fd0332252c2b38141141a08540468a171b86158c61681fd055e010c63e89a91c2606c450a834d057211b46c2803f09e2351c0c98c191c9236641d48345174e1e0c54c8c870dda00e422d864f01ea39c4153858118ce2a4a07ac35f06c6285c50a834d0572283410f8511148600140fb889b0a1a03dc07a408d942a277c046806b0fc902b6148828b051e02263bc86e313e21e54056894b0cce1fb44d58567152e00fc33e880f04fe0b3416b84c30112037c3528a4286c3285450680370c4d0d6614888de81eb10b40f240d79c9239c42948dc310f102364b88a15069a0ae450687e90882062c07a880d0a3e049c24a80d7085210e40464347941a10ac40687a313ba0e3c253433d941a10ac4068a1504aa0d3415c875f14be11a219dca1904c20fb42d142ab8fda131c2fe83c50e2e0aaa08ac6930e95007e010801f1359044e08981151189047608d811d1189006600b801913590c461ca839114bd0a9e32b8d851b3238a469d85cb1a9e36946dd86af11b2128443b8a9f0ab6356c37e8d5c854b34cc2e540cb8dc6032a14ec9cf14ad0a6e49b80c68533178c45f420f942a361423689bc83ef28540c8894f0d1601bc19d82f083bf285415e8357006e10ac0e68971137506d671c8e3b0b221eec48e81de832f1d1418841838e3615ca0bfc3a513b9050e284801d1ab6260c14c852f0e8a15ca099cd3b049104b6079800e80db01b4643412598ce2252056c12d024a1dca044c05d142e0b341ce81290902285432280a301ee003c3ca89f101121de436a87730282285432280f701c614c412f828b115e04cc0a180ad06b223ec1b087f5053a17b203bc1bd0ace01740c1819713521e54112810b0daa1de427e89f10ee602240a08a0d02fe125421c8433036a0634112821f017e1ee454b803f041e14440a28999001e001434580770fc906d650a86330e3e038a0cbc79503061de436a89f113a226a43b983471335060e50b81bd00ba122c1b78687142a14c436a87790cf227c4051871f10b905f621e86e30ace1de43ca817d142e01744f887730d3e050450689f1142a0af424484fd06920a1c2248a9712aa00fc14684c30fea2564145828f06be0d8c4a082d70306089428184c104ca190c2a3827901ee169c00787e48307065c24a894f08dd05f650a805d0f2a13f423c812913e2159c34f81f7141a18fc557407186de01c2081c9f1054e040c3ae40e981f2363206ccc350aa1032e4f88a84815b0a3c056405d80ba28543ca80cb00ba285450c843c81971b8c4f889ab0b62264c41a827f129502a650c87d912aa16d40da82a480db0c4c2b68a9880bb02a42b586e104760d2450c87950ef213f402e80a90f2a15ac07484fd058a0a1c5488a9709e21fd450c8955067a05f450b405d819626344f8883705a212044d487730d3e285c0a08a0d04aa0a6c12f825312d20bd4345831f07ea07bc1088217098606240c187e506c6017403680d881530d2450c80a9019626344f880af05a212044d48a1704aa0bd44aa8567143226344d48a17139e27c406586d50f2a1de427e869f0ee6283413f81410cee043c1fa868f03de0622140c6d309d902a62b38a190f2a13f4143895507062a5c27884f70fea05f450b8517050202a20beca1912aa0b1436a8349139e22ec283822506ea27c4057817c8ddf0ef43a487088ddb158c4da46b7974e1e0c6338a928d5b199c3804071858a11e403844ed89da08d231aca9f081d1196146863487bf03dc1ef4347825a199c1fd42839a6636146c682831b4223641b38347117e36dc232833114fd0f0628483c08d57095423c89688d3b261c529466b9a6619aa2e5cd3b0b9519e64d585be8b9325542e4466b84921d5c3648a92849334cc6a78757153e26c45494147953215020a1c143049104ee0a3813b0b1d196e50687990cab00dc41e464d800a23ea0bdca19092205ea057c43d015d192e23e819082fb2834095864704f2285450681cd0d1e16140c48183077a043c01a817c86eb196c4f883750fea24c221ec9f1014610f22e5c3cd082916ce55a8e308b6320dc2e5459f84f2191a153c955115509de1be82a6849304ec2ce41cd942a095423c82f482fb28643b38a150ef210ac2c6877712fa25dc2cf86430b6216cc12481cd046a05f413b87d5046102ee01b80ba8c8f285412a847905d9190e2dd89f904f21bd231fca0f02561a3c24a4635852225544984573942226e413284ff0ae616f2194c32909c634cc52e89b1060d18ce26380a31335161e6d68daf066222742c343c18ac626fa1a9ce2907a60d4c6d2846d0ca236ec32b88d9078118b66d68daf0662297444e89828c571f540a5461994320dbc2534613808631a4509456f94221b8c2b7461185fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c333866903320c9403787a5140e1fb434a4199941a159c0978919064a1b140378a0d0cd2199c4f8811504ae0a4440c8811124a291c35c81ed133105f601c89f1044a283409780f5143205f42168425085e00ac1488434831b17642d6411585ee0bcc4a7875c80572864248810b030e00ac289818d0d1609842d1811500e905f650680370072089409780f506922864248810b001602643b3817d00360084130824f00ea0a4415188b3055905f6506868b123102661a4818701321a2a0a6c33b11d9051654f87da822b0fe41b183ac81eb00e44f886e30ef228544d586330e3e038a046ca1906e61b9201cc2870071018e1648a86807318f401c89cf00161b8c4f88063053a248c50b825f13e21b8c2b387f50986269c459876904d202dc5214063941a158c63e8c19104a0d5431c819313e200e40578a1508da36146a386e31c9236642b382cd00c61b8c01c89f1015e285412f87f5134e1da405b89cf12420b342b38a0d0256255412a834905ea0fd40f98129098622ec5214063942e384c4d484af1a66370c1c18ba70f2a1f7c2258121016e30b4462835d0f06010c54c8641190e19244da845b136e193c3aa86571b4a36ec46c88770cc6018c506812b142a1aec10a80f480c72e4c53785811a76353c54f87db117e386c7198e410a6610dc16f8a8b0a1e38f4338862f0c3e29746338a6880a31f3c10640398c7a00e2025ca171c2a392408a4039811a28542368d850ac631f460c882506aa18e450681931a8e27c47248d990fbe30b40fe835d0086012c7388039042a2e4c63381fb18e2150454989b50b020ce410082a508b636943278dbb00a2285415c8a9080a32e9c53480890fb6370c3574039809627c43718795129619a43338567011a28541a48a190016018c06f8a171352081428280391166215406685c703a6073c0e885d7103215d425886b903da290a01cc795009602342b38a151b86306441281fd06ba010c2b18c7d06aa18e45068193185a28640318ba70f062a6464389b5067228b473887df08da36146a38e491b3200e40558b9314de16046338201054a29a422d8da50112193c14140398f2a023450a89f10dc60ae402585670692037c50b89a91b8628643818e13183220940fe835d0086158c63e83550c7228340c98c2d00c62e9c3c18a99190e26d419c8a2d1ce236140058e49028a0c94028805b05e6151c03d829f052e15c42e98d5b1a6629bc01c41459b8611b47148d471b32260c37d864908b6193c32b866101ae36ec6d287551a6626da06fca1505721b8c506812b085607dc3d283610d260d1a031ca1513e21b8c1a48a0d025602c41b280df142e152c102404b983220940fe835d0086023450a89f10dc61e5461685670fbe11b46c2856318fa0d5431c8a0d032638a450c8d471c92366410f8383174e28b43c18a99190e26d419c8dc300c6085410881f503e62e4c5378c670aa604a42c08a6906c60d7c50b8e1304020a9404484cf0a22116c462864f009634cc52e4063943202345068a1513e21b8c3ca83831b86306441281fd06ba010c2b18c7d06aa18e40c98c2d174e1e0c54c8c87136a0ce42b38a2d09120ae41a4812b0fbe11b46c28e291a8e39246cc8145142e384c4d4814d1166018c3dd80f5172629bc2c08201054a116c6d2864f1b76195c46c866110ee38c47208533086e0b7c545850f1c7a38b470d88bf0fb602246338a68829b285c4d4879513e21b8c4a5856706921de450c84c3051600fc01288cf03fe22c4454846f001e03dc288864306d61d1c3a0875b096e07940e7849b0e36214a0a2ca0d0256077c0fb411584020a9422d83aa81bf285412a8a0d08560d9415c83f505b21a4408a854c811b1de450c800b0dc627c43ca894b0ace053411085ed0dc627c44d581190e0618cc3bc8a9102fa199c25d80df011a1a941358a43028905f650b825f0986038c459871b082105163a9849a82330b34168880e815b27a4465408d8cce1152044cd3d1a9e10ea03cc215006e046203bcd3314b9002e143800b13e21b8c3ca894b02820664506805d09fa02bc0be8a15053a26341a48a170902095419e854d03ee07bc31f406985720d943a540398f761604056400b93e21b8c3ca8199141a064c60c8c2d0fbe02345c98779129605040448039044a017427e8495142a319c15c8a91174e0a140fe81fb055e2a642ac85410dda01dc738818f1b863614278800b0c6e39241a98a171c2627d469986410a221fe446280ac807330b44f886e30f2a06640fe82af141a064c60c808d172607ec54c8559001618dc63e8c870dda0ce42b18089142a0ae42368d851c5213c46a3894b0ef2050402e84fd1b320d4c50b8e13007207bc0f98c670a221fe424a8a93046a23143dd81450b02001432482a50d16116c6d2864f1b760c3c33080d7001e1f9403c80690e0900e669989f10dc6017427e87950332252c0a084f1011a02241a9828f051602340448a1508da36646c28c2d13e21b8c3ca819903fa0abc506819318322e4c0fd8a990ab2002c31b8c7d190e1bb419c803908b6193c50b8e130ac62a5c01f84f11a8e3924153808d011228542368d991b0a30b44f886e30f2a06640fe82af141a064c60c8b9303f62a642ac800b0c6e31f464386ed067200e422d864f142e26a470985631c52159c54b84f11a8e252c0a08e490a92) (q (ReplayFast.packedGroup 6 0x8c50a806306920014506895505a627c445586e30006063c01a87770b2a11442db852500e628ac12c4005800a0904010818b0b0a03fc01d8811102e22cc4548025116603042a9402580520f54145828f04da00940224029862a0c742a383270052174c2ea849d0966150c25240299152159c2248a1713521de437189f10cb61734292878d04b2030c51f8453039e150c37f865c804b01241384005942a159c50682d3077a00942a3808500fa08cc4b18005049e09e40db84bd0caa196c2e282a311660292011c9f1015d006e1488029002e27c415c8567089200ac506842b00361de40058255069200bc0118481134a26841d1854d0a9e09e44dd8241107a1a8402884bc8047005c011898c8077159c3bc86e313e21f3c3ea84bd0f56149432d402f84aa27c4506842b12aa1a14039828b051e03c440b822b0faa08ec3d54023802e00ac0148a0d0856006c3bc80390016159c246845f08f200bc4d48977141a255412a83490ffa153413c803b04aa00d415187e5056e020c011403b93760ef441e824112da22ec25e402f802e27c42248567005211e44ac802b141a10ac00d877912aa1b8c12a87fd0a9a09e434785950cb616fc0db803b097a08a44fd402b802e27c40574029802e27c450a80ae80370a4402b801712aa00e400586e313e200fc50b89a909be018c0178039002e015c01f8a17141a1b8c4d489f100362834354810280372564522842d12aa22ac01489930036062c48c401b869a285c4f886e31352018c3bc8a0d0056006c190824f12c61b0448980f7017500ae50b89a9141a1b8c345823302be11442ca80030a4a1a640158258807f27c400b8959085a015c506880d007e0d3415c87a500c2120412982e480c31b8c15c834d0f4a10b44068779141a0854172897106422a742f280b915aa0b6a02bc291002e285401c8a0d0d52040a01fc039002e040c3548a0c805f01f419280248057073c4f940298d522832012ca3913b1008e1dc881711662b0a00bc63d13e2087407a82b90072286400b802300fa0c9402d88b3007d008e50680f500722864248800b004600940c7818b0d1601a401440258046005c01c89f1044a283409780f51432042c0058187092a03040148025085a0a4421a4025802e28340978a19005600d4119802503fe03f456c402b941a04bc00b81f502b500a6248801b0042098419080bd116601d2011c25f002f002c01c80f50cce19a4506812f00460c9415c8a1912be09ac03e805b116600a450b8491002e007403486e3069200ac50b89a90ace0894506812f04ae0a444088483124a291c35c81ed133100ae3bc86c104ca1c743ca841080532864085822505720c9403e805b1166257c135802904aa0ae450c832500fa016c1af836313e208941a48a0d0922042c08a805703b607cc0de875d01bd00a60c3876705222042011ca0d007227c4112812f01ea2864011842d084a10bc01587f50869008e04d8567141a04bc334866701ea00e437189f100c2008c014868b0292093c062841e805300a450b8a0d004600d44a2802f013628644f886e3001600e407a86670cd204bc03087671c260ae40858099141a00bc01a8c19104a0d540fe835d0c6e064c616809b172607ec54c85591a6619044d486e3007227c43bc82250fbe19a433380f508da38a46cc80cd06ca2e9c54a86ed0702035c17f83bd05722864248808b08d61a34377808f0b4d022e17f8a190922042c14580930386022c0ed40d78eba36146e1845b0c9e195c33080d71b7636942e58c67050903362a980f4813302641b282b9019903163f680c4819b22cc076826b10221e543f880cc81db286424884cb0f2902f650b89a90ef20d2415c86e3000a2a8412785470d8217142e989d681330c6c02d826704c20f0c1dd8083046608ac07680fd03921682047c2790b7d008e50c89f10dc6002c01c80f50cce19a4506812f013601843b383490046063c0c5868b04c2093c1488075054622cc26488148047008c506809b0052285c4f886e3001600e407a86670cd204bc4d480610ece1de41a482b90d1e1ddc2ca86430a4a09fc25d808f116620440e888530e3d023e2a980f480473064412835503fa0d7431b8a0d032630b404d8b9303f62a642ac8029142e28644f886e3007203d43338669025e26a40308d330c821d9c7098779044a0d2415c846d1c52351c6cc849508a205743bb85950df6260c633856f04f2149436086490a82361412582f10976095c127845b0dda27cc32789b703ba06943aa80031b4a08cc6dd80ed061e198406b8463096a008c11540618ace089415c8a0d143212440858061030e0264345802f02922a8420f80830d1a1d72014c6e300721de41128a0d025e03d450c8491021605340c68495017a2864219843904aa0d2415c8a0d005200bc25c808f0bca05f413083c304661bac09381e304c905f650c8491062e020c47a408f84aa283418f83f5077a049c0f1808f01c625b453287fc817b00e450c8a0d025e1b8c11280f504aa0d2415c82a3017a17940be418d85722864248868b14da2a841b980830fc905f60ae858d1222120417a40bd941a26ec347889281371b8c2b380390ef203d41a482b9141a2864248800b006e05f400b801d00fa0c944af806f00d2016c13588b306c60d7c0cc8425031a026c05e81e7011e038c392419993e2) (ReplayFast.packedGroup 6 0x26ac50689950522001c388853109fd05a60578c7105be16bc0ed8094819f07d450a813d027228340f98141027e07c4067815b00ca1f92067ca1503e607c423f80ab02721f94067853682b700740558a15050e25542408d471b86305c4128c6701420d5c2fd87a508da361401081b11a6639245068ca900861b6c4e78ab112420e044f689eb155a0a4422d8ba709ea13943f281690242385403584ff18e21f842d7815b060214da0adc0351a760a946cc86571a9e1c5446c81f71b1a056a0fbca9f0a56260a067c13d027228542fd806b0fc228641ab87a50156033a0faca17135228344a1860903ca164c0a086db029d07c650a813d027217ec52f87e4819f0d8c17f80930bce0fbc06781f10b2e23320f9c25704aa285c30489a907f907be6c688d91b42068e1b388c304de03f20adcda11186386c06f85010a66056a0afc64f02bd040650c810108020f62088c2df11b204420cec4d91419066661f8c410346031c0ce819883db09bc1b380fc83d30e5c1c68156804300740108a0d0256207a0f3ca0d006e085409588af0d4e075c1cd80c883c7158c63e862114ba138c2d441e182020fbc1f34197916614da087ca0d047e1d140cb852b021e16f407b889b02da27ba0efc6650dd107764e38e410a66194446186571c36039c71683d6804300740ee802113561b6c16680ab139e18cc4f589ed0e0e0a1c26185df052222cc3c589550a06038a0d0c1a105c1077650a85a5142a077423082bd09d201ac01081df06fa1f920efca1712860aec47f81de83bb285401081dd142e250c15d88ff0b4a077e01089550db60a3438380ab0522237c3f389ed13d605a427941dd942a0af41ab81cd057a1c1c308868683b714cc152890a83a705c427f41c9865609141f941bf8662260a0c0c18105c506ee3c281a482cb1e2c10a8a6a8043072438389ab0146007405585df042a1b6c39b81bf059a02ac261836306be0a442ef821304322864244836f0c32124c0f484210de6001c238879f040610cc35f81bb0122059401081d3046507561fb827901260bca0dfc6db13561e2c50b865f0c12250c0d081bf05c1074e159845c83931c1c1668a150d76007405585df04320d7c50c836304260b3450a8129142e26a44a186090b260fdc25b8257069a07243c3809304f2118417641d19c9214ca0e4ca15069a0b3400e80ab0bbe04a450b89a90f0e225c13c8a54838b1e3c21141c38f1e1e7451241bf8c62285a0aac1550da506ee09c81c50e99053e5068785037e053c14041b5918a036a015c8c3144211b4015895c83671d0c2e041a7918e00ba0a8c8c70be102160a8808483330ccc19b8a2282bf195c0af418d864e21ea097c46d0ca21ca4187812e822b02bc08a41898ca2061e3948102830315b406e417d824215b404f40fd8cca03f207ac6610e2a02bc46c89c701e904464e3811082df01ac2aa415f8e2a04ba0adc09502b5057604a82e882b70ba421b81598cca035c0a6c43f1c4d034670d80d0829334cc1c041458196368432b80c5025f198446c80af138e045616f81119c8203c2081c65711b203fe33089c701fb02bc07ace4105d203c6299809481df36dc22c40ed8cde38fa073c5210cc5037e2908e3281af21dc33140d190ee38ca066cda71b79032e6d28652818b36946de40c386aa18e2060c3550c6d02be738866c812b39c42fb401595761ab2006c00d0fc9004e00a8012811f0b945064079825601e203dcaaf142901063558a14806726a40ac4031867e00b61718312803b02bc00e89f1000a1b8c08884c5107609fc1468291134d007605789f1000a007441888e2803b00740198031031e023c50b8a15069a01ec50c810b04aa08940958189005a1cba019c01d142a023c50b82550856001437189f1143228541a68a17157a25b4296401d815e27c4002801d1062238a00eca19142a0a3400e834d00f627c45068225021600cc04a8291008200b40c088de803b1b8c4f88a19011e285c00280c1142a01ec0558a190216023c50b8005018600740378a9c8187285450c8a1709720ae4248827b0616130a060ca1504aa0a3c50a86a3157a0b1c52f40bd84321bcc21083b080f701ec002404b9ce2012c2c08c67152502ee738804b0b5e319c63840b9829622ec11a40af815e18f43548a0c815f01ec00240698f2a159c03440a59c8214cc70d843703aa039a04fc25d1555026e22d865081331bdc1e0408f8132001406586a9011d026603d8004811f283414681a6811716442fc8243099d02160b7858e80f722b42b384430dc61de40d989d10a8a1e542f686bd00d220e43e987f1046a21ec0f085b880eb06e41b988f080e709dc50b406989e2174c0774061838a03aa02dc349058a2824451405981a201a2002c28d0009015e20d847f06b612aa028c2d702510126472814a808b16442fc8295036900fe04f81ba807b22fc00c814480771b24366829a8073366433a802f1b4900d66cc86530c9e36942368d830b9500be1e985cf081d00ae6998d470b0d00a61c280fc804b0d9421340239c7238ec2c887a70df61eec48f891d0d420c942788a4300f6016a010c0590fc9006e6a38328802f00f424a4005850e0012005c2cd05a21a0a002c9f1002e25541ac8a0d02560a4400b801b142e27c44d486e30072137c3bc8a0d12aa002c4ac88ab0d620b4c4a08449044a))) (q (q (ReplayFast.packedGroup 6 0x285c36d801d015626a450686091392042c0e7894303ca164c067809d044a05a204ec02b142e2834085809d13521b6c4a186090b2627240e781e503321e7c116828d09de0b840b98175097e126a0ccc02b142e26a436d8a0d128618242c9810b003a02ac4e481cf03ca033c0b4410b813a00ac50b80211352203a04ec02b142e283433d88dd003a033c055867b0056285c4d48a0d0c1227244a181e50b2628541a6810b05a225fc0e78345116606640158a171352283430489c9039e25fc00e80cf015619ec4a181e50b2620ec170809d02aa151409c4199807e05a43cf82250d661ad411a84f10f220b0441f82390f85042e00e80cf0cf600ac50b89a9141a18244e482571286164c50a834d0156042c50c853705720d7c1b18291000e1e7c103821903aa086a0b4c943040e055410d817105c105560b2820682731e7c0aa8738813b059404e40bd8ca22a7c32b80bc822328541a681ff14ee1ec401d852d153a1d1424083ce80af10fc1f483eb0de60f4402b87c11c920e6409c410787f621c44fe40bd8cc236340578729022100ae143802b141a0a3405e89550522237a05ec021017a00ac070c9ab101e1b6c0f88a0c817b007405580cf03b6361401081b1003a32a460b882518ce02840218ab10292116c50a82b908da0d440ff8a19087e38a41468e491b8600ac05580cf021600fc29b835f06c608146cc8c2d0c9e02460b4819c80570084147802b012226ac50f883703e902464aa80210362007465480cf01560d440ed8c17104a319c0508043156205241468e490522370c085867b13d627b46998d47141a28546c281ff08da07cc15c803f0a6e116c5d388b306be0d8c090850318e216bc1528d3b0ca2353c048801d0156008450a853706c60d7c15c835103fe0a44085867b017a25e427f82790ffa1f8423f80e106420bec17e86f3017e0654210843308ba07844b540bd943e001c362879f064602f410340919c4e02444bc84ff04f207dc3fe87e11b1a11fc0708729092e066415888d903c6068a048c0ab142a14dc1b1835f05720a4450f800709021b141018a5f06461f94210805f09b500ae6a38d33003a32a406780ab0042076c60b882518ce02840218ab1136e06c40a4828d1c920a446e1867b13d627b45068a191c5210fc10689ab11aa1f5c01582d10bde14f441b8835174e3854170812109ea31c40f785af1b0634ec0a881fd109a353c44782408057008400e80cf0156076c10688d51b3226ac50c843f1c52351c6998ca9182e209463380a100862ac44db81b10292158c63e828d1c92370c085867b083226540488767086610e452d802b01560a4415c80070f3e084c103402b9b06116c083822d185a05b45d38783187e048454c8a930b5e138c69d80350112363401c8da111b200ac0f64107941a26ac3eb88d51b32286421f8e291952305c4128c670142010c55889b701560a3472482911b86081c114878b04321cdc1f7832b118a09ec327875504d61c5446c836701fa271c70a837f03421392048c0911b3200844d58a19087e38a400e80ab03b60a34724828f0522370c33d8d470362305c4128a0d195210644ca82290f3e08b40038ba705720a840908d83020e0d741ed8c6700860be46388ab11b5a16bc0a482a508b6194438a88d906ce03f44e3849f1c2909064628a9e847f26dc633888f18e214242d7896f045734ec19781fc845336644d580ab051a39246e181b1182e20945068ca9040e319c39b80a10a1221640218649156226dc4b7864f0426360c3aa871511b20d9c07e89c7093e3852109c78b05220ae4003871101c5083650c843f1c52008400e80ab051a39241a880cf03b6370c08581b1182e20946548a151b0a11b415c803f0a6e319c5d3835f06c60284090804318e22ac42d78149054a116c32882051b321c5446c836701fa271c70a89a9185a0672102ca1906160c0418683e5146e1bca0ffca1505721e920edc4fb12a505a60508043156228542368d85090226a41298e15018e195c06e866102d1067650c843f1c52305c4128ba702420d740218ab10db6158c63e8d47141a28546c287a508da116c633864f18e216bc152871511b20d9c07e826f118636846c6808909c61e14069803b0d6d050636d88d513a2019c4918a1500d61bd209cc5b301f9042e10987dc819f2834067810b142e127a041c13d14c60a2c0418802821704e409e80cf03fe008400e8a0d14c604f40678a190516200c041813f028204e46998e29087e076c6c1810b019e00844d5880f106a04f411d8531033907fe3f2823b03e907f669d80350072040a0fcc50304e507d601089ab141a043450f883509b107c60cd82aa83df32a460b882518ce02840218ab1141a2a445d381ef024231c2085c2a11c92305c4128a0d195227b44f58aad05222e9c27a8c67024202845098c71156207ba041c08307ba1244085876303f107be0d8838108b60a1c6a389b71b8626ac65485af0db6235469d82a5006a1f5c6cc8d4f03de14f470a865701fa271c46c871500720cc409a41ef9b860ecc003878f07e6293c38a8a9f03dd076e506801d027e050409c813d0042033c145880303b62124426884703e220d411d819d8db626ac3198a0d04e61c5c1e2819c83e31b6c05589ab13da27ac148853709ea22cc3eb8273111e1d1c39084e70d4216aa0edc6db0542) (ReplayFast.packedGroup 6 0x363439488d9138e03f43dd8335185a36643c180968093012450b4053885e014c047404983ce0cf201fc0210362007465480270ea22e9c0d68c670142010c5588149051a39247148a191b86351c36d803f1356235429888dd142e38546998079087e08fc61680d8807f0d4400e828f004e00dc3ac879f02560b740558215142a0ae429b81f3007e01fc12880cf00d61204179868f0106285c215838f02c500fe0108351142a0ae40f9804908da06c400e8ca9004e1d445d381ad18ce02840218ab10292361422d803f1b32193c0558537051a39247148a190eb21e7c6e182911a8e1b6c003897912fe05dc69989b713061d5438a88d906ce01940374083942a0ae436d83110a22282c5028579148501be50b8e15087e03fa032c351142a0ae4024835f006e38a450c801d0eb208bc09580ab1172085401086fb01fa271c709842b0022015c049854d074a11f40c8816280932854037832505e500fe0108a1503e60074055853705720d441478a19004e1d643cf812b05ba1b6c186830b13a2151418087330d8a0bcc361827900d620ec41c867f04a20b8411183da804f00840248027135628340868a1f0fda08dc41b81f4805726ac36d89cf0c65009e1488027009200ac5068955082e237a013ca1501560d3401382b90d95009e50a801d015600ac01f8065004e076a01fc04912aa2854010801d0156370c4f589ed1b0a00ac60b8825141a32a4086846d057200fc29b8417174e22cc1b1835f022239240908503008607ac558814908b607cc1478c6718e216bc15286510106255408383010d8a287a041cd990e2a23641b380830056105c01086db015601245068609135213943a787bd143e1f9c0b8825105c20c440e788968107285c70a8091015628541a6828f141a07cc29b8363116600ac20b82b900920dcc35180cf047601ac23f815b05c20bcc0ca825b0faa020c22740919c4e271c07e8e391c7610141c5840707a2297c12887e6810713f41d04049850e00740558091141a012450c808303b5029e41081508093029c04880490156008450b89a9141a18244e4894303ca164c00e82250db6203c28281cf0e3e030c277813f02d1030e0e982e0814f00ac50c8091003a0dc450a806510060dcc05381da8123008402480e10121027615287550b5e007c3074091942a0074010802b1432012404e846d1b3228346c286db1c52305c4128ca901561fd4061801d142a00840158a19009202746cc81b1182e32a41b68e490222319c0218c2d1562052450a846d1b0a116c327835703fe286421f82b91c52305c4128dc3007e0242061ca171c2618244d489430d2e164c0f289c90ede073c6168169045a2e9c090878306ba010c55880210362052422d864f003a32a46e1828d0cae39246338096813b0d5c36d8a850282285c14786a280930a1c36d809d003a02ac50c8a0d0092020c0ed4049804206c400e8ca918ce305c50c802b0092285c0888373051e2ab45d3812114262ac40a48c71013a26ac1b68e49087e38546a38dc31c5228342d788d50fae20840a88d3303fa34ec6a78a9f118a14c41f1409d943200ac0248a1706da392421f83731c2a38a450a809d018601943f240c3804200744c48ca9185a030a088c82518ce028204eca15143200ac0248a1706da392421f83731c2a38a460b809d021601943f2410b9b0a28540108dc3003a209465488d31b3200fc2368ba702420d740f580431562052422d864f0cae03f44e388d90e2a0494152409d805628640248a17013a2852061cd85182e209463380a1008631f42b180c315620ce40a4845b142a370c506803f08da04445d380dd0f0631c454985af09c60a9469e85270ca236340c340cf94be1f9204ec373051e05bc35140498db628344a189a90c1200ac024822d019e0b4429e897f142a027435d883b0a8a20e445682e1027228141c88395060221a2067ca0d004226a446988dd013b366400e8ca9182e20940248225045a2e9c09081eb06ba010c55881490042370c714802b142a3614236845b082e193c724809d142a0ae450c837306221f9204ece130cae30b43c18c67012f158c63e8c710b5e0a9438a88d9138e199407e80af088e0ba4549809509c614cc69e852714f6390a024c04913522834304801d0156286401580cf05a214f404b813b142a0d34055837307220e54085809c8277281444b81cf0276096c0b4413b805626a45068897039e095c502801d05a202ac29e8a150d760d344a1860902aa059401387e70476011c17987c3090e0c0442082c0819f012450689431352182400e80ab0056033c12d892f125a1d34103807f0f16086c09e86e706a20b8435281a50276021440a828f11660a841a2413d925a24bc0248a0d128626a430480ab142a04f450a834d04f200ac1c8839505d504f650281a50276021440a88b30a6d033e50688dd009228344a189a90c1200ac09e8a1906e60e441ca80ce827b28140a7410b942a04f440182c314bd01265068943143200ac15d8373005628344a182bb072a0e4450687e5051e0122067ca150572297c3f2409d840e0bb413c821a80930a8446e8a5e80572834067802b142e250c4d486090b2607944e4809d004226a4304801d0db6287c4e7841305a2073c2828a1513da27ac05586bb108a05a414888b30f3e08944aa85030a0e012439d409d8056)) (q (ReplayFast.packedGroup 6 0x1042008cdc3142a0d346c2801d004e001c3ac822f025602ac45c82dd1c5208541468e4918ce11b429b804d12e201e445780490021013600e8ca9004e1d445d381ad183204840f5835d00862ac40a4845b18e216bc1528651007e008436d8a171c262a1432b8d99012e1e0c6164049871e14b2003c01d004e1d643cf812b05ba02ac3a88ba7035a00fc01086db032632a4147828d06a2319c05080431562001c03f82510542011c0a085551b32066c6168993055603740d88d85142a11b46e184c3010602ea003c03f051a007465480270ea22e9c0d68c670142010c55880210db601244d58531111e013450b807910b238543eb88c511aa36640d881491c921d643cf8d471b86015c14782910572001c41b88350791015e6c1845b0c9e195c02588d90e2a1d5469989b6809b14f431d4049807e00740138751015628540cb82b9051a1d64117879f025622e416e82910db6085429b80070022285c30489a9128628040f289c90b260f1c32c81bb039e1d0c27884d480230d7c50a8037143210ac00880490de601ac3f2805f011a05b40b1403f803a32a402b8021004e08543a880ab02560b743ac879f007e01fc0378c190222010c55886db016e1a6c4628d47174e06b409081eb0c92105c7248955139e08bc6e189eb13da0a442b18c7d032600dc14783510fca0a846338047098631c42aa88cd11660d7c2d78a1f0bb2140c699882102a234ec260877b1a9e21cc6168629153e366401a878300722a4c46c84e306ce29746c78da1009a038c3f6857f1439013650a8d85009a11b430f8a171c26230c31784af01ae386c33880df093101be08686db12aa273c1488037051e0d443f282a10476011c261855509b222cc50f81cf0c5620d444b8507142a09543d6872e80af007401380210eb21e7c36d803f016e1d4434d88c512aa273c5d381ad015627ac4f682911a8e08540958ca9006e06c4147828d0c92392463380a100862ac402b802112aa02ac4f589ed00de26ac2988a1f03f20b4426b406f803a009c3a8810d06a200dc3ac879f0db602dc4aa80ab13d627b410a812b142a0ae40cb81f3000e140c4bc84c109fe05cc13c857915360bcc26c8a3509d61a3c0e789c501ee058a02bcc19024231c42d7882102a2015c4d58531143e0b4426188b30a0613443bd80f7035622bc0ab87ed086213dc4e08935077204dc0b54057803a32a40138751174e30640908c710b5e06b4050804315621b6c3ac879f016e1a6c4628955045e02ac6e18d470ac631f410a812b032628546c2846d0572065c29b82a5000e140c1af8651098234cc4398c2d1a7636643c187151526092446c84e31b1a0d9c52e81e30c3e230c3178e1d01be013450b8e13095e035c4ab404d942a1a9c008864b0679012e714806f143101261af8a150572286400887e10de6024a01fce291432007401380210eb208bc09580ab11721d445d381ad05ba370c6a3856318fa08540c98ca9006e06c4147828d06a2392463380a100862ac40a4803f183204846388c870b5e20840a8804911aa14c46cc804d00fe09441508047098623341af805300ca285c4b88079115e0e3c51e83930b0630b46c1878300950136010804911aa366400e8ca9004e1d445d381ad18ce02840218ab11a8e00fc60c812118e216bc41081b1029205441468e4906a200dc7148a191b860a4410a812b009a008446a8d99003a009c10a80ab0a6226ac6548751174e06b463380a100862ac46a38c19024231c42d788211c5228643ac822f0f3e04ac45c8dc313d627b436d856318fa064c23682b9032e14dc327800706be20d44bf884b0d660c24056816d02ce30b41ec87831526138c69e8527007223641b38057142e384c42d89c7123e1e0407e84f1004613542bf8262809b360c15280cb011e008446a8d991a8e20840d8814902a20a94065801d004e085401b853113560a347248e2902560b743ac8dc30db615dc0a1804d006e085409588af03ae1a9c1cf80c8809b384c32b8d331a76353c54f80391b1a07f446c8da11c72271c0438665015e0132047ca171c2a25c403c843f0cae28f407a406591aa26ac6a388210db607a42bb8e13028634cc1154053806e08540958e391c76133c1db83b5010e0ffc029404d90b20ba446180951c3614cc7168e42809300746548c67004e1d445d3803f1832048463885af06a20a3c01b8e29143204ac16e8d47042a2854024807f04a201ac0268555119a34cc69d8d4f00ca0074654802700421d445d381ad18ce02840218ab11a8e30640908c710b5e20840d8814902a228542368d85054a1944055819705720a3472480370eb21e7c6e186db042a07a42888e130cae023c4bf86b3118a2a7c6c6872911b2271c07e8e390df61eec1db83b5064a0cd418b408f804200740558a150a6e0d7c15c8c19051a392401380370eb208bc09588b90db60854361841902162a8471c84cf076e021c0294065942e25c403c8a9c809300fc00e802702560b743ac80491a8e00746548c67004e1d445d3803f1832048463885af025634cc69d8d4f0eb21e7c36d8a1505720a44003897f0d660854032817f06790196709801d1952009c0108751174e06b463380a100862ac46a38c19024231c42d78821036205240a88a1508da361415286511b86195c0558197051a392471487590f3e1b6c28888c5153e) (ReplayFast.packedGroup 6 0x1f7c222855915620e046c2845b0c9e38a450c803708da36645c982e7141e30b40c0835d018232a4699841d174e02443ef84450ab22ac41c08d8508b6193c7148a190042305c008843f051a392401e8e1518ce00c400e4037941a306409b81930ac2172c69d81210a3a10ec6c680f106ce00dc21f828d1c9203f46e18972806f34cc6548b9305ce283c616818106ba2e9c04887df088a15645588d85183228340c985610b9604842368d99018210741c0845b0c9e04dc69d851d0876363407883671b4238a450c8a171c26271c029828d1c9200dc05780ef05be187c04a85331c8238e471d87a70802142452e82871a8d00766e1801c807b39240f98785069236143ef8ba7195236645c989a900c6182419083251b860a1c0638d470ac2172c69d81211a9e047c4b98a9f13061d82008cc1703e60d242368d9917260b9c5078c2d03020d740608ca91a6610745d380910fbe11142ac8ab10702361422d864f1c52285c70989a900c62814190832505de15842e58d3b0242370c1438d471a9e0a347248011008e00f44a2402197260b9c5078c2d03020d740608ca91a6610745d380910fbe11142ac8ab10702361422d8e291432064c0a2843f051a39240aa8a19141e05144a18021052210d2010c287051a00820aace1518ce15042cd85cb1b8600420a7ca0f055205ec54f8c7d0a3a158c05c84e2828b1e1450b89a90d2e281444b81cf0f86121c42082c10a4a1452031c9a900c6236a07ac0f50b3504566548b9305ce283c616818106ba28340c98c1903f62a642ac8ab1174e04dc3ef85611b86208469e8089012d007600e869c810332a45c982e7141e30b40c0835d1432319c5098ab1032630640fd8c710a82166c4108a17085604ac21f8e151c520ae4146828b1c9205141478365002e26bc1d78081022a0c841fa8185042e084421c84331571051609b8d3d0112370c04b414399522e4c1738a0f185a06041ae8c1903f62a642ac8ab11b322e9c09b85611a7a022441080391b1a29d40234021943209546548b9305ce283c616818106ba03040c989a90e0600840488a990ab22ac414481491c920d24236869705a2351c6cc8e290a7a236c6e18d850d1e116c1d3864f18fa16bc2b182a50242011c4b9808909c6319c05c414192e601aa09fc62313aa24144aa8534827b15a405d413b8a561fba072ca0f185a039209cc8990385029650b8e15087e0292035c8d906ce01ac070811e81ff1b2407f4137941a283c0c98c2d0fbe2e9c60c8ca91726319c29d41318a72044203cc02f00f1025e6cc8096824b297406f41219b3211b438a40b9985a283c3ef80b881cb064c28540df9b32083a02cc9f1043a199c33480e4808f236408f8367008e384c01b40239c7238ec3d38023123e22c451a40379c36037c02c8053095e02bc7148036823f23641b380fd84de03f2084c02d190d013e0848491154a04ac48d8953016a02cc46786a304ce0d041268ab708660fa4027411b8a4a167208cc4e318ce14fa08ac2bf116d02f63d987550179027e04f8a991952166c2b08c1701eb064c07a41118a561744368410f8d661e7c305410b879a17c2084c34b042e22f2083ca1913521b6c4e7860c816f1b6c4e7811f016d03fe3c286cd0076046c14040c381a61e2c36f80c3041503d66338540802f04ac00b40f19b3211b413a40e1808e384a06ec62112c103662368728819b11b432840a19b4203343e380a0819f08c425d87ca81732e4c5d380910a7d02a60548589097602e2064ca1912aa22b43ec8589020e0f82047cd3d0112023a061c79f127502ee2e98ac4815b305c5c987df006228344c38ca90c7902ae52e8298802b19a400a40a1938e390451082d4812f00bc0088673028902465c9855c811f069c03c408d816602d4032408780ae187a041cd991b1a36844618a2106620cb430f80c700ad01fe0448d8c80f3366401c80cb020501be6cc8d470c5e06fc3d7406b9c36037c02980af05d21f1404a40658516042202dc56900b5017e70e80de80b3039c08a404d809a286202bcd33060d014e06b8665095e38a2026ce2903bd009615c80248093039c2394047887e0ad2021c8c314420cc453f861e807f370c081402788da062200ecd85142a052401f4007803a001c013812b120d00fe152845b0021001e1438006806f38b416f8e4301e1005e0c78016804304ac116851300b1005e1168016800f008401f800712aa1b6c4e78997124600ac50a8505142e0d34148828d0dea237c03581310fc900466cc846d02bd002e4e883fb12cd001e00e8ca9004e1d445d381ad000e3064090835d00862ac46a381930016105c0088021135600fc6168783153216bc41081eb029205446e18e4911aa046409582dd00fe36643ac822f015622e47148a190ac631f410a803706a2130c3f2853118ce0d7c0238a93119a138c0298d3d0a4e019401c802f11b2032c1b3804a8017370c010801111aa26ac00e8ca9004e1d445d381ad000e306409081eb06ba010c55881490eb208bc3cf812b015622e416e8e29143200fc6a386db042a00dc147828d06a214c47248c6718e216bc410815100160d4401b822f0156286410a812b085604c40f381d70d4e12ac1508167068a1d941ec400b942e384c00585050aee1c0c1a281431a66043c459835f1a76353c54f81fd0f76133c278842f0306)))) (q (q (q (ReplayFast.packedGroup 6 0x14e6548b9305ce283c616818106ba03045d380910fbe11142ac8ab1051234cc1c0803d1432004450b828d1c920a2c6e1843f1c2a38a40c9812b01d6011c4678d3b12a60f342f88c7d03fa319c0a78d470cd500f65078a190022285c1468e491b8610fc70a8ca917260b9c616818106ba38a40298a9118ce0b3c15c828718e2284c0ec8d831a8e2ac40a4845b00c628645078011142e014c54882b91b060a1c5c982e7185a06041ae8ca918ce07645098ab10292116c058822d006e1b7423389ab0a6206dc6a38c71051a392421f8e151c52020450c8a0f0022285c0298a910572360c1438b9305ce30b40c0835d1952319c0ec8a131562052422d828b059e200c01b8d4718e226ac298828d1c92370c14780650b5e34cc01e4081982e07ec6e18ca91a6613ec4db8c7d0b5e04cc0fe4063941a30640c9828f03f61504032859b18fa158c41080e509c6023a029ca0f1432004450b828d1c92370c21f8e1519522e4c1738c2d03020d740608e29174e02443ef84450ab22ac4144806319522e4c1738a0f185a06041ae80c1174e02443ef84450ab22ac41448037135614c450c8011142e0a347248dc3087e38547148d330702014c1438d47136e1e145d385630102319c056408182a226dc36e8d3b03fa353c54f8113023a23ea031ca0d026e064c02382011a7a0f342f882871a8e023a029cca917260b9c5078c2d03020d740608ba701221f7c222855915620a2401b8d33070226ac2988011051a39246e1819302560a1c6a389b7008e054401ec9b71432285c21f8e151c5207f469d8d4f153e10ac36e803d11221422023ca0f185a027a01ec6dd004100de5078a190022285c1468e491b8610fc70a8ca917260b9c616818106ba36647148a151b0a11b41a48c67004a31c450981d9174e2ac401b814908b6193c0818121054a16bc0278a53015900de50a846d1b0a286421f8ca91b3238a46e1828d0292392422d864f0206048415284fb0b5d00466548b9305ce283c616818106ba030450c8037007a127c60c81fb141a064c54c855915620a2409586db0ac6360c2988dc31352366471480111c260a342158e4918ce1444010854110b2261c100845b0c9e0a1c6a382a50e2a01ac4618da11b1a022409b84e315220a3c54982cf00ca31f2008cca917260b9c5078c2d03020d740608a19002200dc01e849f183207ec506819315321564558828902561b6c2b18d831b8627b44f589a91c52011c1168a9106ca02c4143828f040e119c63382d1059622e46a381490d9e085c071841908b631f42d78741049a2a4c410808b09c6023c1468e48808f32a45c982e7141e30b40c0835d018200dc01e849f183207ec50681931532156455882890db6158c6c18dc31b3238a409b8a95130e080469e845b079a105406582871a8e02246c68da10a22011c1468e48808f34f40448039011e01ac71c8e3b11861bdc42c403d80220a1c6548b9305ce283c616818106ba03041a48025174e02443ef84450ab22ac4144814913520a347248d47057200dc6e189eb1b3238a450c85630db6127c5068c19026e064c0958561011234f44108039005e17c4065806b0532319c02b8c7d09f6254c30d80c3009e15a43c58e1301c600fc3898022806f38a41468e49007a1b6c4d48a15051a392401b84fb08da36646c2828719522e4c1738a0f185a06041ae80c1069200945d380910fbe11142ac8ab10512052422d864f1a8e0ae46e18e2914321e140f9860911b60c8419280c7013e0a94090806b12e602243b086fb007e384c0278c1718ce14ea01eca1508da36646c2828719522e4c1738a0f185a06041ae80c1069200945d380910fbe11142ac8ab10512052422d864f1a8e370c5068c19026e064c2b080891a7a208401c8140806f28541468e4908da36646c2828719522e4c1738a0f185a06041ae80c1069200945d380910fbe11142ac8ab10512052422d864f1a8e370c7148c7d0b5e158c152812100d625cc04484e318ce02e2008c0110db500765d38b93185a1f7c2b080fe8023004400e89ab101e0b445484021831622d4093401d942a00441a4802480232e4c1738a0f185a06041ae80c1195234cc20e8ba701221f7c222855915620e040088d8308b628547148a19003a10fc1468e49006e004450a819b004100de5068c19026e064c2b08d3b006a0f3428e80f900720a1c6a381151b86385408f81430c5a0a62010c9ab13261a043f6401d97260b9c5078c2d03020d740608ca91a6610745d380910fbe11142ac8ab1070200446c1845b142a38a450c8a171c261a5c29e8dc3141a306409b81930ac234ec01a83cd0a3a03e41438d47051a392404b89db028500462368b9305ce283c616818106ba03046548d33083a2e9c04887df088a156455883811b3238a450c80110a6226ac26389931b860a1c4258837106a211c6a389b7051a392400e843f0042066c34082308043283460c81370326158469d81510112193c0408039023e0a6452e8113023a158c633805718fa144436987310a46231200ecd3319522e4c1738a0f185a06041ae8ba701221f7c2228559156226dc4d580c1083a0e046cc8e291432285c7098897141a306409b81930ac234ec0a880890c9e045401c8e391c761e9c02384010a1202aa008c46d1b322e4c1738a0f185a06041ae80c1195234cc20e8ba70122) (ReplayFast.packedGroup 6 0x14446782d71c2600a44e3850900de000c05d83bd11660c7418c8dc304c225cc119804d00fa006c06f406f88da39246a3801101de01dc30f4045807a283c0028ca90ac62e4c5d387df18ce019c4c3808f024211b46cc82e700c60d7461685ff088a156455880c10116007c3278d851a8e04dc0448d8d01e20d9c5068c190089004613781290186384c3dd8e411c360042011c035007a284450780051952158c5c98ba70fbe319c0338987011e04842368d9905ce018c1ae8c2d0bfe11142ac8ab10182022c00f864f0db614444d4800b059a39246a38e29143214c446e8dc3141a306409b88d9032604ac0448367008a15a405a801300a2233c16b8e130052003c06189c70a1203cc332878b0f1234cc30d820b14ba31f43cf8d8f0be6008c05040458016087c507812b1b8600146548c2d007a1f7c5d38e291432154c45c847b06c60d7c145828f0036133c02882991c2612a201aca111352002c01e8b9305ce2e9c3ef806306ba030461685ff088a1564507800519522ac40458d990ac61b6c7248d471c52286450a8d8308b634cc6e189b718ce144446e8067141a306409b8987032604ac69e8089054a00d401c8d8d11b20d9c03781bd12a601540618569011a1e2c4628e1301c629744e3871f0e261c7430f86650c6627fc05089eb13da0112037cc671b3200f43ef8ba71c522e4c63e801b0106187c137804d0c5e23bc037406780c630b42ff844500ce283a047cd4717260b9c5d387df00c60d7461685ff088a15646548ab110420a940d38d850112127c09b408b8672052203ccab103b2052203aca110b221eec2ed813102761e3c3c4842280cf15042b6803080b3139c4148720809721f4452889f0bd5012650a8a110a620da447d403f814a286201ec3830015004671680488017284400580590021002e0058a1080671b6c3a187a88017002c00888d4801728541a480251422004400588d4804f14c42b4856509a610342338262801728440058a0d1b862e4c1738ba70fbe018c1ae8c19005a15640608ca915620ce414381491b0a116c50a83051a8e283c09b803d01120a946c680cd01b223641b3803319522e4c1738ba70fbe018c1ae800b183200b42ac8ab1050e36141828a0d141e00f41528a151a8e04dc0448d8d01b2030419c814908b6033450c8dc3025630b47148027087e0a34724811f01ba006c03a802e804f32a45c982e7174e1f7c031835d00163064016855915620a1c6c28305141a283c01e82a5142a351c09b80891b1a030419c814908b6370c7098c6715820a347248d33004d00ce019804a805f0a2c14789d28037319c5c98c7d0db6158c288801a80172844005801111a9009e06c80cd1c52009a005c00b002200bc0338a17142228540f9819b0f0a274436d803f090225e4035c545142a28443c288ad05721ff42a68279064e0c042af81110e46130c09e8234807f2844469803f07f617f42754067802200bc5088785033628444d486090db613ac01fc8d30e320f141fd4027804e01ac03c80dc805f004450888d519521f7c5c98ba700c60a1c6168091088a28442d7856318fa319c05c84e31a7a0b9c1ae86131562351c4108089005e030419c8149003e38a450c8a151b0a03346c680d9007e285465487df17262e9c0318287185a02442228a110b5e158c63e8c670172138c69e82e706ba184c5588d47104202240178d851b1a036406083390292007c0668e2914221b6c3c2813b0a2223146e18a6700d603746998a5c807f285c70a843f007e00ce1468e48802f1b6c2f0400b9422002c00888d48017284400889d112ce2854045808f14221b6c5078a17143209540088abd002e28541a4808f14220b4450b82550db6004403383a304f220ec41c8a19051a025c3c282e109de10b401980f70b761c641e5819b0015005e506842b002e25b42a740979952023c5088a17051a38546c28b9305ce283c616818106ba184c55881eb18ce31c42d7820108b639242b186db0022274463e8a1504aa286421f83491c52259c0338923157a370c41c883b074625a413c82871a8e0a940978d8d0112138c49c86db0f0a0b84277842d006634cc07b8d3b0b76353c3a28134811f28440088a850db5022e5088d8517260b9c5d387df00c60d740088c2d012211142ac80c119522ac419c8a15050e052422d8d471b86286436d8a85142e0a347248255087e38542a289d1057211b41a48e2912ce2af4432825312d204440638983008e208469980bc8103066c34087ec80f338e471d87a70131018e0be8a0e80a717543ad403d995203d2008c011141e00145084037869e235a008c0111421007e6a380a68023283c145803d0022170c54882cf1005004601e8037135614c45078a190022285c1468e490516370c21f8e1519522e4c1738c2d03020d740608e29174e02443ef84450ab22ac4144806319522e4c1738a0f185a06041ae80c1174e02443ef84450ab22ac41448d330702014c60b801f174e2e4c3ef8ca90d3a319c018401f9a76042c6998ca917260b9c5078c2d03020d745d380910fbe11142ac8ab1050e351c4db8053182e28640088a17051a39246e1843f1c2a38a469d81fd1a9e1d5c54f801f023a0bbc633851880c7283460c8137032604ac0758047119e080469e89530dbe0f342f88c7d0ac61b6c63381b70af60a4c4628a9f00f1)) (q (ReplayFast.packedGroup 6 0x261c10082a5006e01fc6d080c511b20d9c6a3812b142a00042578d33008602ac073805f0072012c7138075001a38f4633885900c101a66c18a0d03262e4c03382e706ba30640fd8027018232a4558833914e2261c10082a5006e01fc6d080c511b20d9c6a38001142e384c25780d71a66010c0558068816300046ad8d5d0226047441388c51056141c09c8130815728340c98c1919522e4c633827c812f0a1c5078a0d03262e4c616806705ce0d7460c81fb004e03046548ab10672158c6338147130e08040008225025636646e18a150a62360c1528955006e02ac5078a0d00022554112812b142a14c41c1805508061e2c2b489ab014600ac4e786db13da27ac2df81b70e821c743898719012e126c44f84a311c102ae4d5802b139e1b6c50f89ed13d60b4441b80ab026e01fc6d080c511b20d9c05a80bd000225546cc8dc3142a14c40468e27035e02c404740bd88ce121445c84c30b7e085c45983630e821c6428181c9125e12ec46185571c2a021a05ac0010db6285c70984af0a22035c01e82e9012a012c05880d0811f021c1378e150cca12bc04740b19a66010a057cd991442187c2b18056815704ac0588a91051e0b2c11340a794ea01fe6a3807e81331df450b40439b06285446188ef1a8e010a00cc01902260262052cda10143230c043c0d102b200f417480870129026625684090e2a198446c803d138e022204bc3870b31024e06b80d1011f00f4044c04b02b9021e025804d087e389c3cd406981a2011403440838f0a293203ecd33004501b6699802080d3012c71e807480931e143048068807f018c03640398092013401c82e9007e38f407080ec80ef03a46d080c511b2271c025803905d200fc71e80430f3500061468287000101d601c803f05d101be236809a80d32814140406785ce0604507406184fa387428d404d9c860742025ce4103a1012670e8e2c808b386c338403f9c922a3201ece49015d00e67248624806f116c06540358816193a016c02d0ab1009e54c8558804703e4207402181f2363a00fca9f1b1d00464d589a2801b0084508400b82762842001c1b91549000601e800b1432284436d800313a2110c01382c50692004450b8479004600440058a17004e283c5088003003e002c50c836f058a110c31e8ac9141a0004030800d0912181a00fc01f142d008e5068785006a028c01140358c8e09e401a883913160b844be84ef01aa10b41ef403584aa01aa008ca0f1422000c013834900160b1401e84430a8a22b44e886db1352003c0088a0d0f0a07cc505813b11b609e4323857d10721f4c0c64011807a284400180290016283c013800f0db614444d48349058a22b400f80110f0a07cc3048a0511b60a0418080bb0ad2154a008cb9305ce00f45d387df00c60d740608c2d0bfe11142ac8a110ac6283c001802718ce019c4da808b0016003c6c2845b005232a44c3808f019a370c00f8e130cae04ac4d486db1c92351c7148a19183204dc0448d8d01b223644e38665002200f450880030052002c4568839006a0cd405d879f0ad2134c104823d02f100d650886db141e000c0138511007a219409888c50016262c6e1802917262e9c3ef8c6700ce158c6548987011e003c6c28d47026e02246c680d911b2007c709846d05ce018c1ae80c1185a17fc2228559136a022c22d8e491c521eec0ee86211a662972008c0350ad211ec145828f00360b5c06e819f09e2004201ac6db13a226a44cd89ed1c2600f40148ca91b86144400588ad1c92351c3ef8ba71c5202ec03a8e4108ae38f47168e1b01ba006c0de80c3118a34cc52e40299352110c4368ac8801f1b6c2888545115a274405186170246003c395402780062844507800b142a028c0138a151356002c051803d115a1b6c30b85e90a2212f40078388804f285c0138a151356110c36d877900d21efc0248ac8804f008c00f8a0c804726ac29884430a8a22b44e886db03361e140d986810fae09cc468872b046212ec4f584f100961f4c5418810803f286414582cd09120dbc0958061119e22e4261836306be0c2c1f286f3042e11d401b400f866a02ec3cf80268007002c50c8003142e0a2c007828f00a1003e6a38b9305ce00f45d387df00c60d7461685ff088a15645088a0f000a32a45588563001628640018a1718ce019c4c388210182022c00f828b06de10fc70a82cd1b321b6c7248e29142a360c4d582a51b86032c32b866100461e140d987d70b162314699800f1a76233c6a784c3153e00e46c688d91b42271c01f88c31b5a252404940239c52286421f8b9305ce00f45d387df00c60d7461685ff088a15646548ab10182022c0338987003e0a9406586570cc2002c5078d47141a306409b819302560184044882f1b1a31f404380a08007002c1668a111432122450780050db626a401a8349004600a43c281f31286182450583c70276236c13c8525064a191c1758a050576118c23b84610da6217c00184f107ca024c39a83bd04d60c0c12681010e0a1d9c2198803017e246c2be80850fe2205a014c0231b0a00d401e8a11141e0014654856317262e9c3ef8c6700ce261c047812108da3664173806306ba30b42ff84450ab22ac4060808b003e193c36d85111352002c1668a19091239246a38e29141a306409b812b011236340788da106ce01142b480b50026) (ReplayFast.packedGroup 6 0x400682870032066c086878512aa0ae41a481bd091a0a3c00f8071139e1a2436d823b01660f7446485c909760d1413c87d512f622ec459814b11f5007e000819b021a1e144aa8a17128618244d481e50b26241400f8a17037a00344d489430c1212dc12b819b0086283c1a4812b00aa282c0a9802f04f2041423082ea803f282c2958525046a232425d84f1010a28aa00ccd33003200840068d330032007c506828f006211e42158255050e351c6548b9305ce2e9c3ef806306ba30640168ab1136e11b46cc80c10116158c63e8109130e1ecc01a8dc3141e064c0958033141a283c09586db000202dc713801f085631f44aa89a9022e30b409b80390226231428486d30a561e5a01cc001095e00341438d471952158c3ef8b93174e306408489870f660b9c031835d005a2ac44db8023024211b46cc80c1011600d46e188d906ce1984506819314ba01b46d088c304de00e463387ae806738540398657026e319c01981c70fc900ce0068ca90ac61f7c5c98ba718fa04244c387b305ce018c1ae802d156226dc011812111b230b400089cf0db602dc2368d99035201b46d088c30066037c3d789ab021e2312010c01f001a0a1c6a38ca917260b9c5d387df00c60d7460c802d156226dc2368d990182022c2b18c7d0212261c3d98035141a370c09b8023024223641b38021141a370c1438c19141e064c09b8c2d0002273c28289eb095e00346a38ca90ac61f7c5c98ba718fa04244c387b305ce018c1ae802d156226dc011812108da3664060808b006a23641b386db016e319c00d806d1b42230c073803d05d20254025805f01be02c43d740219c2a021c4618da10042319c0d440318516014200fca17050e351c65485630fbe2e4c5d38c1918fa04244c387b3141a000400f828f1832283409b80311c26370c00682871a8e32a45c982e7174e1f7c031835d005a2ac44db846d1b320304045856318fa04244c387b3006a195c0008a17095e008c09088d901ae30b44d489cf0db602dc507812b0326043c4628a5d00da368446180d1009601d471e804518ce1eba00fc01f016e1b6c4d48113023a231428486d30a56283c095818b00161ef430e878b01ee28ec0b0403180260b5a00cc00d141a34cc033828f009a0a1c6a38ca917260b9c5d387df00c60d7460c802d156226dc2b18a0f18ce00c44c387b300d2385427d8dc3001a0a1c6a38ca917260b9c5d387df00c60d7460c802d156226dc2368d990182022c2b18a0d18ce00c44c387b3006a195c0008067139e1b6c4aa804f1c4e04dc011812111b2023c4618da101d201b46c28a5d0a6206bc00c40838c6a361406d806080d300342368d9917260b9c5d387df00c60d740608c19005a32a4558808b006a2834507804d09f600044e780170db614444d4812b044a003412a8955057211b46cc8dc3009e186c10480c31c4e045c247878b0ad202cc46284bd0c6a04843f288d9047a23c41b3808f0722230c0e58da109ba0de406d404d837a01340598209044a283a033cc19141a1f7c5d382871a8e158c6548b93142e019c4d486db141e04ac63385110062261c3d9801f118a13ec061401f9b86384c00682871a8e32a45c982e7174e1f7c031835d183200b455889b708da3664060808b006a195c00086350242236403488c31b42007c52e813680cf000450b84af1c2600341438d4719522e4c1738ba70fbe018c1ae8c19005a2ac44db80c1011628342368d991b86158c0de89a9141e04ac6338031130e1ecc01a86570db6030c28888c50c6a048446c80d7026e1b6c02a878b025600340008a17095e384c1438d4708da36646e18a5d00da368446180d1009601d471e879b008a389c06f80130a6204b4417406181b2368446c8087138e230c3328331007a0fc40444059824a017a026c1bd06f62aca006c287001900ce02f81590099003602c8a15001a00044e688310fb2255422180fb115a0d0c0868033119212ec067862b046901661438a0f001a283450a800110d627ac36d883111aa27543ec8955025622b4091854507c221fc43e88810706003c50b8059115a13c419a88131052070a02cc72b0da602dc2268739011a100a007c00f11a90036143800c808700040868a17099a26e404c84d30db2020c024400d800200340868a151356010c0008a15005627ac4f6800d12aa04340518615033612ec46480cf0faa00dc49e4043943e066c3f640378db600cc4d587850a62034c139805911f5003614380430002025c50a89ab143e0b4454880b70fbe04dc5d38a0f141a064c5c98c2d00ce0b9c1ae8c1903f6009c0608ca915620ce42b18c7d14e2261c100812b1b32370c6c182a500fe00dc6d080c511b20d9c0308069010e385425780e7007a0ba404a804b04de017c713842b0db626ac298801b001a187c5514069942e384c257809280c328340c98c1919522e4c63380ae80870a1c50a8001005636646c18a0f141a064c5c98c2d00ce0b9c1ae8c1903f6009c0608ca915620ce42b1809718fa29c44c38201054a00dc6e18383026e01fc6d080c511b20d9c6a387df174e285429880011356273c36d80b713d602c403480431c2a319c05780d102b2013469980aa809b011402680751c7a05340764043941a370c1c18ba70fbe01a42158d8303262e4c03382e706ba30640fd8027018232a4558833914e2))) (q (q (ReplayFast.packedGroup 5 0x11b46cc8001003204340cd801d0066361430286db03e602dc6998d47136e31f450787851b86158c25786091352236c6168761064a0c8404888c5018e027402381210f66236406d83671b42230c073803d05d20254025805f01be046452e401f9c2a195c0cd8001004204340198d8517262e9c3ef8063001a11b46cc85631952319c36389870b96048405c88d909c6029c043401d9a6600341438d4719522e4c1738ba70fbe018c1ae80110c262ac44db846d1b3203040458563000200645078c7d05720d24147801d006230b4048803f130e1ecc01a86db1c4e066c086878512aa370c63380b909c6008c09088d906ce007c70a89c70cca00bc051802b0442033c4f689eb119212ec01b8a58805f003415c8349051e00c471382871a8e36646e180011b0a0734020832702620fc403b401f893e167c28a401d9b86384c5c982e7174e1f7c031835d01820044309800d050e32a4558808b08da366400c819b0086361430286570002285c2578d331a8e26dc63e8563016e1b6c4d48049185a044c36680910eaa011c09087b311b2036c06b8da11186034402580751c7a011406f8a5d09c6319c05c40119a6600341438d4719522e4c1738ba70fbe018c1ae8011182e00b455889b70182022c00e8e150032066c00f80210db607cc3c2846d1b320d246e1856318ce02b43d980350cae30b40178d4705ce018c1ae802d156226dc2368d990182022c3d980350cae0ae424089ab04a625a46c280c70b9614ec090807f11b20292017c02f0c061d0c275402f8db61e14006846d1b32000450f80d3010223146c28755005d00ce4d587ed143d00be06d81211b4203c40504011803a385400682b906920a3c00c82870336007c01086db03e6283c3c28d3317260b9c5d387df00c60d746a3846d1b32370c654819318ce284c03c8ab1136e30b4048809f0f6600d432b80031c4e00bc30187430abe0044275402f801a0a1c6a387b3136e07cc6cc8dc3000200cc24089ab0a9a361419385cb005d00ce36d8785001a000450f80d301022314041401184f20042017c131036a0182001c12b00060a2c4e9401d801a0ae41a4828f00320a1c0cd8001003e00844e786db03e61e145c982e7174e1f7c031835d018232a4699841d12aa351c2368d991b8612bc20986091352236c00b8d850ec20c944c1803b0c92181400e89a90002273c36d87850a2a0f1c13c85250e320f7446480650ced007660b802d003a30b455887b30b96036c0908da101e2230c1b380e7007a0ba463380950a76016402540218002273c36d810d0f0a285c4a186091352005c52088750fa2073c25e82811192134c270811a803f) (ReplayFast.packedGroup 4 0x140c0a588ff12021a6439f81c3110e04c2005c011001200044ea8a170a0a005c41c828713d627b450b89a908861b6c00080fb12aa22b409f82310dae18043148929125e164c37c89cb0a0623fc27c873f038a04c2004c287001a0024147801106920b1400087d9115a002c4aa89d5088600c4054400b824604c419381cc80130024008800d115a006450b87851286182450b80010db626a43b0888a801334cc1438e131b86351c5068011141e064c60c8ba7172632a43ef8c2d0ac204dc53e800d05ce018c1ae802d01822ac419c8381136e01f450b800f1b0a01bc32b8001095e01fc06c88d901ae0a3c236800b13521b6c507812b115a00044aa854513aa06f402a847b01861e2c2b480b30a2202ec08386990d1a14d400987270e32233c52888a70012091c02983be8017000405b8c7d0db600446168d47142e12bc70987df174e27546e18563001a32a45c98c6700360374068804b00ea38f4022862f0bea356c6ae8113023a209c462882b0a0e04c4005879d111a289a00cc00109e2016c05d4011801a00441a4802480232e4c1738ba70fbe018c1ae80c10022184c006828719522ac4045846d1b32000400c810d033600740198d850c0a34cc63e8dc3003e003415c834917260b9c5d387df00c60d7406080110c260a1c6548ab10116)) (q (ReplayFast.packedGroup 3 0x1b2c261829105160b5c45989550fb2204402e81290052285a004c003000a00040e08a14800b000c0028a0e8007003400183490049000e1438011000203ec006800b04aa002436d88d513aa005c00c8dc3002200240078e1511aa3614006846d17260b9c5d387df00c60d740608c2d0122283c0c9802719522ac40458047054a026c32b8001051e03ec00582550db627542b1800318ce31f405c84e300fe036446c808701ba015c0098c188033004c5064017800203ec46a858901920fec1938a1f090201ea009c10d07f6287c240806a801f22b400087d912aa03ec36d89d50a0a005c4f689eb07f61b5c314892f0a6a) (ReplayFast.packedGroup 1 0x142200040038a0e80030a345088003001227c400080050dc600542324009800a000c0008acb141e00241a482c5051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040400900000804000a000000004000000088028000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040400900000804000a000000004000000088028000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040400900000804000a000000004000000088028000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 75, 77, 87, 91, 122, 157, 159, 174, 183, 204, 207, 218, 226, 235, 243] 0x808040400900000804000a000000004000000088028000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
